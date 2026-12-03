# 施工蓝图：议题 B — `rcarrier-close-20261202` 有限带 `[121, 3001)` 纯 `N` 扩窗捷径

- **日期**：2026-12-03
- **分析角色**：议题 B 有限带扩窗分析师（只读源码勘察 + Python 精确机算，零编译、零修改仓库源码）
- **核心结论**：**直接可扩（零改缩放参数 `B=128`、零补前缀表、零重算 `events_scaled`/`xfer_evreplay_true`）**。只需将 `cwb_wall_psi_lcm_bridge.v` 中事件计数斜率检查的两个小常数字面量从 `(floor=12004, slope=1/6)` 改为 `(floor=484, slope=3/13)`，即可将纯 `N`、零 `Reals`、字面 `Closed under the global context` 的 `lcm_upto (4*n) <= 64^n <= 65^n` 证明直接从 `[3001, 25000)` 一步扩窗至**整个 `[121, 25000)`**（完整覆盖目标有限带 `[121, 3001)` 并向后重叠 21,999 个点）。

---

## 一、核心判定与关键发现摘要

1. **直接可扩判定（`B = 128` 原参数 0 违例）**：
   - 在冻结参数 `xfer_B = 128`（`cwb_wall_xfer_cap_data.v:88`）和冻结事件网格 `events_scaled`（9,700 个素数幂事件，$q_0 \in [2, 99991]$，`cp89c_s6_leaf_fseg_upper_data.v:52-4939`）下，逐点精确机算全部 $n \in [121, 3001]$（2,881 个点）及全窗口 $n \in [1, 24999]$（24,999 个点）：
     - `xscanA events_scaled (4*n) <= 768 * n`（即 $\le 6 \cdot 128 \cdot n$，导出 $\mathrm{lcm}(1\dots 4n) \le 64^n \le 65^n$）的违例数为 **0**（不仅在 $[121, 3001]$ 上 0 违例，在整个 $[1, 24999]$ 上同样 **0 违例**）。
     - 在 $[121, 3001]$ 上最小正余量 $768n - \mathrm{xscanA}(4n)$ 为 **`+2916`**（出现在 $n = 123, 4n = 492$：$\mathrm{xscanA}(492)=91548,\ 768\times 123=94464$）。
   - **代数预算拼接（`xfer_splice_fold_Z` + `54/13` 上界 + 精确计数斜率）在 `B = 128` 下同样 0 违例**：
     - 原 `cwb_wall_psi_lcm_bridge.v` 之所以停在 $n \ge 3001$，**唯一**实质限制是 `xfer_ev_slope_ok`（`:822-829`）硬编码了过于保守的斜率 `6 * cnt' <= max 12004 q0`（即 $\mathrm{cnt}/x \le 1/6 \approx 0.166667$），该保守斜率在 $n \in [121, 490]$ 产生 370 个违例。
     - 实际上，`B = 128` 与 `54/13` 组合给出的精确允许斜率上界为
       $$\frac{128\cdot(78 n_0 - 54 d_0)}{52 n_0} \approx 0.23253610,$$
       而全网格 9,700 个事件在地板 `484 = 4 * 121` 下的最大事件比仅为
       $$\max_{1\le i \le 9700}\frac{i}{\max(484, q_0^{(i)})} = \frac{113}{491} \approx 0.23014257 \quad (\text{在 } q_0 = 491,\ \mathrm{cnt} = 113).$$
     - 选取有理斜率 **`3/13` ($\approx 0.23076923$)**（检查 `13 * cnt' <= 3 * N.max 484%N q0`）：
       - 全部 9,700 个事件 **0 违例**，最小整数松弛 `3 * max(484, q0) - 13 * cnt = +4`（在 `q0 = 491, cnt = 113`：`1473 - 1469 = +4`）；
       - 因子 `13` 与 `xfer_cnt_bound` 中的 `* 13` 完美约去，常数钉 `xfer_ln2_margin_pin` 反而简化为单行 `(12 * Qnum ln2_lo <= 128 * (78 * Qnum ln2_lo - 54 * Z.pos (Qden ln2_lo)))%Z`（精确比值 $0.99240173 < 1$）；
       - 该 `vm_compute` 步进只做小二进制 `N` 整数运算（最大中间值 $< 300000$），**完全不触发 295 位 `ln2_lo` 大整数除法**，毫秒/亚秒级通过，无需新增 `vm_cast_no_check`。
2. **`lcm_upto` 定义核查**：
   - `rcarrier-close-20261202/work/cp89_wall.v:75` 消费的 `cp89_lcm_kit_leaf_lcm.lcm_upto`（右折叠 `cp89_lcm_fold (N.to_nat n) 1%N`，`work/cp89_lcm_kit_leaf_lcm.v:458-464`；零公理副本 `qimport/cp89_lcm_kit_leaf_lcm.v:459-465` 定义逐字相同）与 `qimport/cp89n_div_kit.v:42-48` 的 `cp89n_div_kit.lcm_upto`（左折叠 `lcm_nat (N.to_nat m)`）**不是同一个定义**，且同名冲突，必须加模块前缀限定。
   - 但两者都已导出相同的递推引理 `lcm_upto_succ`（`cp89_lcm_kit_leaf_lcm.v:521/522`）与 `cp89_lcm_upto_succ`（`cp89c_s6_leaf_ppow.v`），因此只需 **8 行**纯 `N` 归纳即可证得 `forall m : N, cp89_lcm_kit_leaf_lcm.lcm_upto m = cp89n_div_kit.lcm_upto m`。
3. **关于「全带 $n \ge 121$ 零 `Reals`、字面 `Closed`」的诚实前提登记**：
   - 有限带 **`[121, 25000)`**（包含全部 `[121, 3001)`）：可**立即无条件闭合**，零 `Reals`、字面 `Closed under the global context`。
   - 外尾带 **`n >= 25000`**（或 `wall_S_rs12 : forall n >= 3001, ...`）：经只读源码核验，`rcarrier-close-20261202/qimport/cwb_wall_rs12.v:6-9,75-78` 与 `uncond-close-20261129/work/kit/kit/cwb_wall_psi_lcm_bridge.v:39-52,1277-1280` 均明确登记 `wall_S_rs12` **尚未铸造**（仅导出未断言载体 `wall_S_rs12_form`，`n >= 25000` 外尾待指数值传递载体 / 议题 A 合流）。因此 `bridge/rcarrier_wall_closed.v` 的有限带 `[121, 25000)` 立即闭合（自包含 ~435 行，或复用 fold 叶 ~145 行），外尾拼接段（~40 行）待 `wall_S_rs12`（或 `n >= 25000` 外尾定理）落地后直接实例化即可实现全带 $n \ge 121$ 字面 `Closed`。

---

## 二、核对过的源码文件与精确行号

| 文件路径 | 核对行号 | 关键定义/引理与实测事实 |
|---|---|---|
| `D:\ComplexAnalysis\attn\uncond-close-20261129\work\kit\kit\cwb_wall_psi_lcm_bridge.v` | `:137-213` | `gen_sumZ`, `gen_scanZ`, `xfer_capf`, `xfer_cntf`, `xscanA`, `xcnt` 及 `gen_scanZ_app/all_le/all_gt/step_none`（全区间通用，无下界限制） |
| 同上 | `:218-313` | `xfer_gcd_transfer`, `xfer_nat_div_transfer`, `xfer_nat_lcm_transfer`, `xfer_hl_bridge : hl_lcm_upto n = N.to_nat (lcm_upto (N.of_nat n))` |
| 同上 | `:318-560` | `xfer_lcm_jump`, `xfer_scanA_at_event`, `xfer_fold_ok`, `xfer_fold_base0/base1`, `xfer_fold_step`, **`xfer_fold_bounded_N : 1 <= m <= 99999 -> lcm_upto m ^ 128 <= 2 ^ xscanA events_scaled m`**（已在纯 `N` 上覆盖全部 `[1, 99999]`！） |
| 同上 | `:619-671` | `xfer_cap_budget_step_Z`, `xfer_splice_fold_Z : xscanA * K <= 128 * d0 * cp89f_scan + xcnt * K`（全列表、全点成立） |
| 同上 | `:822-843` | `xfer_ev_slope_ok`（`:827` 硬编码 `6 * cnt' <= N.max 12004%N q0`）、`xfer_ev_slope_run_true`（`:831-832`，`vm_compute. reflexivity.`）、`xfer_events_le_99996`（`:835-837`）、`xfer_ln2_margin_pin`（`:840-843`） |
| 同上 | `:858-1021` | `xfer_ev_slope_sound`, `xfer_cnt_bound`, `xfer_seg_scan_Z`, `xfer_budget_N : 3001 <= n < 25000 -> xscanA(4n) <= 768*n` |
| 同上 | `:1050-1114` | `wall_xfer_lcm64`, `xfer_xscanA_sat`；`:39-52, 1277-1280` 登记 `wall_S_rs12` 未铸造（外尾 `n >= 25000` 尚开） |
| `D:\ComplexAnalysis\attn\uncond-close-20261129\work\cwb_wall_xfer_cap_data.v`（与 `rcarrier-close-20261202\qimport\cwb_wall_xfer_cap_data.v` 逐字节一致） | `:41-49, 88-99, 163-184, 226-295` | 确认 `events_scaled` 起点为 `q0 = 2`（共 9,700 事件至 `q0 = 99991`），`xfer_B = 128%N`，`xfer_capA cu = (128 * cu * d0 + K - 1) / K`，`xfer_cap_budget_step`（纯 `N` 除法恒等式），三个 `vm_cast_no_check`（`:264` `xfer_evreplay_true` 核验全部 9,700 事件 $p^{128} \le 2^{\mathrm{capA}(cu)}$、`:267` `xfer_cover_run_true` 核验 `[2, 100000)` 素数幂完备性、`:294` `xfer_rank_run_true`） |
| `D:\ComplexAnalysis\attn\uncond-close-20261129\work\cwb_wall_xfer_proofs.v`（与 `qimport\` 逐字节一致） | `:492-548, 605-653` | 两个 `vm_cast_no_check`（`:493` `xfer_forallb_events`, `:548` `xfer_cover_run_unfolded`）；导出 `xfer_cap_spec`（`:521`）与 `xfer_event_at_ppow`（`:605`，覆盖全部 $2 \le m < 100000$ 素数幂） |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\work\cp89_wall.v` | `:73-77, 175-210, 224-281, 297-303` | 导入 `cp89_lcm_kit_leaf_lcm`/`_ln`/`_qr`（含 `Reals`）；直接计算覆盖 `[1, 121]`（`wall_direct_121`）；`wall_of_upper_hyp`（`:246-248`）前提为无界 `forall m >= 114, psiN m < Q2R (27#26) * N2R m`（`psiN m = ln (N2R (lcm_upto m))`），并明确带入 4 条 `Stdlib.Reals` 经典公理 |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\work\cp89_lcm_kit_leaf_lcm.v` 与 `qimport\cp89_lcm_kit_leaf_lcm.v` | `:458-464, 521` / `:459-465, 522` | 定义 `cp89_lcm_fold` 与 `lcm_upto n := cp89_lcm_fold (N.to_nat n) 1%N` 及 `lcm_upto_succ`；`qimport` 版已剥离 `Reals` 头部 |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\work\cp89_lcm_kit_leaf_qr.v` | `:36` | `Definition psiN (m : N) : R := ln (N2R (lcm_upto m)).` |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\work\cp89_lcm_kit_leaf_ln.v` | `:11-18` | 明确登记 `ln_1_minus_ge_partial`, `ln_atanh_upper/lower`, `ln2_ge_partial/le_partial_geo` 在 R 线中均被上浮缺席 |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\qimport\cp89n_div_kit.v` | `:42-51` | 定义 `lcm_nat` 与 `lcm_upto m := lcm_nat (N.to_nat m)` 及 `lcm_nat_S`（纯 `N`） |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\qimport\cp89c_s6_leaf_fseg_upper.v` | `:23-27, 92-93, 230-255, 541-546` | 3 处 `vm_cast_no_check`（`:93` `cp89f_events_asc_true`, `:242` `cp89f_walk_true`, `:251` `cp89f_start_true`）；`psiN`（`:230`）为 Q 载体前缀和而非实 `ln`；覆盖 `[114, 100000)`；明确声明不证 `U(p) >= ln p` 与网格素数幂完备性 |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\qimport\cp89c_s6_leaf_fseg_upper_data.v` | `:47-55, 4939` | `events_scaled` 9,700 事件（与 `s6-20261125/` 版逐字一致），首事件 `q0 = 2`，末事件 `q0 = 99991`；`:4939` `vm_cast_no_check` |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\qimport\cwb_cp89_lnkit.v` | `:651-657` | 295 位精确有理常数 `ln2_lo = n0 / d0`（$\approx 0.693147180559924$） |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\qimport\cwb_wall_cp89_fseg_41.v` | `:67-97` | 仅因 `:67` 写了 `114 <= 4 * 3001` 才把 `cp89w41_fseg_54_13` 锁死在 `3001 <= n < 25000`，实质对全部 `29 <= n < 25000` 均成立 |
| `D:\ComplexAnalysis\attn\rcarrier-close-20261202\_recomp_logs\*.v.log` | 见 4 份日志 | 暴露 `-Q` 命名冲突：`cwb_cp89_lnkit`（`qimport` vs `work`）、`cp89n_div_kit`（`qimport` vs `s6-20261125`）导致 `cwb_wall_xfer_cap_data`/`_proofs`、`cp89c_s6_leaf_fseg_upper` 尚未在 `rcarrier` 沙箱编出 `.vo` |

---

## 三、Python 全点精确机算证据

所有机算均使用 Python 3.13.2 任意精度整数与 `fractions.Fraction` 直接解析 `qimport/cp89c_s6_leaf_fseg_upper_data.v`（全部 9,700 事件）与 `qimport/cwb_cp89_lnkit.v`（295 位精确 `ln2_lo = n0/d0`），**零浮点判决**。

### 3.1 网格与常数解析校验

- `ln2_lo`：`n0` 295 位十进制、`d0` 295 位十进制，$n_0/d_0 \approx 0.693147180559924$。
- `events_scaled`：共 **9,700** 事件，严格递增；前 3 项 `(2,2,...)`, `(3,3,...)`, `(4,2,...)`；末 3 项 `q0 = 99971, 99989, 99991`；`qimport/` 与 `s6-20261125/` 逐字节一致。

### 3.2 `B = 128, 256, 512` 在 $n \in [121, 3001]$（2,881 点）上的全点验证

| 检验项（$n \in [121, 3001]$） | `B = 128`（现行冻结值） | `B = 256` | `B = 512` |
|---|---:|---:|---:|
| `xscanA(4n) <= 6*B*n`（即 `lcm(4n) <= 64^n`）违例数 | **0** | 0 | 0 |
| 最小余量 `6*B*n - xscanA(4n)` | **`+2916`**（$n=123, 4n=492$） | `+5887`（$n=123$） | `+11831`（$n=123$） |
| `2^xscanA(4n) <= 65^(B*n)` 违例数 | **0** | 0 | 0 |
| 原始拼接 `B*d0*scan_cu + cnt*K <= 6*B*n*K` 违例数 | **0** | 0 | 0 |
| 精确 `xfer_cnt_bound`（`cnt*13*n0 <= n*B*(78*n0-54*d0)`）违例数 | **0** | 0 | 0 |
| 原保守斜率 `6*cnt <= 4*n` 违例数 | **370**（$n \in [121, 490]$） | 370 | 370 |
| `xfer_cnt_bound` 允许最大斜率 $\mathrm{cnt}/(4n)$ | **0.23253610** | 0.465072 | 0.930144 |
| 实测最大 $\mathrm{cnt}/(4n)$（$n \in [121, 3001]$） | `113/492 = 0.229675`（$n=123$） | 同左 | 同左 |

### 3.3 全窗口 $n \in [1, 24999]$ 及全 9,700 事件斜率检验（`B = 128`）

1. **全窗口 `xscanA(4n) <= 768*n`（$n \in [1, 24999]$，24,999 点）**：**0 违例**！关键检查点：
   - $n=1\ (4n=4)$：`xscanA = 461`, `768n = 768`, 余量 `+307`
   - $n=29\ (4n=116)$：`xscanA = 21698`, `768n = 22272`, 余量 `+574`
   - $n=121\ (4n=484)$：`xscanA = 89260`, `768n = 92928`, 余量 **`+3668`**
   - $n=123\ (4n=492)$：`xscanA = 91548`, `768n = 94464`, 余量 **`+2916`**（$[121, 24999]$ 全窗口最小值）
   - $n=490\ (4n=1960)$：`xscanA = 360061`, `768n = 376320`, 余量 `+16259`
   - $n=3000\ (4n=12000)$：`xscanA = 2212394`, `768n = 2304000`, 余量 `+91606`
   - $n=3001\ (4n=12004)$：`xscanA = 2212394`, `768n = 2304768`, 余量 `+92374`（与 `cwb_wall_xfer_cap_data.v:45` 逐字吻合）
   - $n=3165\ (4n=12660)$：`xscanA = 2343496`, `768n = 2430720`, 余量 `+87224`（与 `cwb_wall_xfer_cap_data.v:45` 逐字吻合）
   - $n=24999\ (4n=99996)$：`xscanA = 18480830`, `768n = 19199232`, 余量 `+718402`（与 `cwb_wall_xfer_cap_data.v:45` 逐字吻合）

2. **全 9,700 事件单遍斜率 `13 * cnt' <= 3 * max(484, q0)`（避免大整数除法）**：
   - 全网格最大事件比：$\max \mathrm{cnt}/\max(484, q_0) = 113/491 \approx 0.23014257 < 3/13 \approx 0.23076923 < 0.23253610$。
   - **0 违例**（9,700 / 9,700 事件全过），最紧前 5 事件：
     - `(q0=491, cnt=113)`：松弛 `3*491 - 13*113 = +4`
     - `(q0=487, cnt=112)`：松弛 `+5`
     - `(q0=479, cnt=111)`：松弛 `+9`
     - `(q0=503, cnt=115)`：松弛 `+14`
     - `(q0=499, cnt=114)`：松弛 `+15`
   - 简化常数钉 `(12 * Qnum ln2_lo <= 128 * (78 * Qnum ln2_lo - 54 * Z.pos (Qden ln2_lo)))%Z`：**True**，精确比值 `0.99240173`（差值 `rhs - lhs` 为正的 294 位整数）。
   - （备选更宽裕斜率：若直接使用 `Lplus_cert = 10383834979/10^10` 而非 `54/13`，允许斜率升至 `0.24694746`，但 `3/13` 配 `54/13` 已经完全足够且无需改写 `54/13` 代数。）
   - （注意：若直接用 `xscanA(q0) <= 192 * max(484, q0)` 单遍步进，数学上也 0 违例、最小余量 `+2573`（在 `q0=661`），但每次事件要执行 295 位 `xfer_capA` 大整数除法，计算成本极高；**代数预算拼接 + 小整数斜率 `13 * cnt' <= 3 * max(484, q0)` 完全规避大除法**，是最优工程解。）

---

## 四、两条路线对比：路线 1（纯 `N` 扩窗捷径）vs 路线 2（`wall_of_upper_hyp` + S6）

| 对比维度 | 路线 1：纯 `N` 扩窗捷径（推荐，主路线） | 路线 2：`wall_of_upper_hyp` + S6（不推荐） |
|---|---|---|
| **覆盖区间** | 一步直覆 **`[121, 25000)`**（含 `[121, 3001)` 且多覆盖 21,999 点），甚至给出更强的 `<= 64^n` | 仅 `[121, 3001)`（且需改写 `wall_of_upper_hyp` 为有界版本，因原引理要求无界 `forall m >= 114`） |
| **公理洁净度** | **零 `Reals`、零经典公理**，字面 `Closed under the global context` | 强依赖 `Stdlib.Reals.Rpower.ln`，**必然带入 4 条经典公理**（`classic`, `functional_extensionality_dep`, `sig_forall_dec`, `sig_not_dec`），与清洗目标背道而驰 |
| **核心缺口工作量** | **0 数学缺口**：`p^128 <= 2^(capA cu)` 与素数幂完备性已在 `cwb_wall_xfer_cap_data/proofs` 中核验完毕；只需改 2 个常数（`484`, `3/13`）+ 8 行 `lcm_upto` 等价引理 | **重大未闭缺口**：S6 的 `psiN : nat -> Q` 只是 `cu/2^40` 前缀和，与 R 线 `psiN m = ln(N2R(lcm_upto m))` 不同；需在 `Stdlib.Reals` 中补证 1,493 个素数的 `ln p <= cu/2^40`（而 R 线的 `ln_atanh_upper`/`ln_1_minus_ge_partial` 已被登记缺席，`cp89_lcm_kit_leaf_ln.v:11-15`）+ 素数幂分解 `ln(lcm) = sum ln p` |
| **内核计算开销** | 极轻：复用已有 `.vo`，唯一新增 `vm_compute` 是小整数循环 `13 * cnt' <= 3 * max 484 q0`（$< 0.1\text{ s}$，无需新 `vm_cast_no_check`） | 极重且需在 `R` 层对大网格做有理-实数桥接 |
| **`vm_cast_no_check` 依赖** | 继承 `cp89c_s6_leaf_fseg_upper`（3 处）、`_data`（1 处）、`cwb_wall_xfer_cap_data`（3 处）、`_proofs`（2 处），共 9 处既有核验，**新增 0 处**；`coqchk -bytecode-compiler yes` 通过 | 同样继承 S6 的 4 处 `vm_cast_no_check`，且仍需额外实数分析基础设施 |
| **代码量** | `[121, 25000)` 闭合：**~145 行**（复用 fold 叶）或 **~435 行**（零新前置依赖、自包含于 `bridge/rcarrier_wall_closed.v`）；加外尾胶水 ~40 行即全带 `n >= 121` | 需数千行 `Reals` 级数与 `ln p` 上界证明，且成品仍带 4 公理 |

---

## 五、精确待写/待改引理与文件施工蓝图

### 5.0 编译前置：`-Q` 路径碰撞清理（必做）

从 `rcarrier-close-20261202/_recomp_logs/` 实测日志发现 3 处模块名碰撞（违反 `_RULES-rcarrier-20261202.md:46-48` 单一路径胜者律）：
1. `cwb_cp89_lnkit`：同时存在于 `qimport/` 与 `work/` → 统一以 `qimport/` 为唯一胜者。
2. `cp89n_div_kit`：同时存在于 `qimport/` 与 `s6-20261125/` → 统一以 `qimport/` 为唯一胜者；并将 `s6-20261125/cp89c_s6_leaf_ppow.v`（`qimport/` 缺失此文件）纳入唯一 `-Q`（或只读复制到编译路径无冲突目录）编译出 `cp89c_s6_leaf_ppow.vo`。
3. `cp89_lcm_kit_leaf_lcm`：同时存在于 `qimport/`（已剥离 `Reals` 头部）与 `work/`（保留 `Reals` 头部，但 `lcm_upto` 定义逐字一致）→ `bridge/rcarrier_wall_closed.v` 必须绑定零公理的 `qimport/cp89_lcm_kit_leaf_lcm.vo`，确保传递闭包零 `Reals` 导入。

按序编译出 5 个前置 `.vo`（均无 `Reals`，`coqchk` 需带 `-bytecode-compiler yes`）：
1. `cp89n_div_kit.vo`（已有）
2. `cp89c_s6_leaf_ppow.vo`
3. `cp89c_s6_leaf_fseg_upper_data.vo`（已有） → `cp89c_s6_leaf_fseg_upper.vo`
4. `cwb_cp89_lnkit.vo`（已有） → `cwb_wall_xfer_cap_data.vo` → `cwb_wall_xfer_proofs.vo`
5. `cp89_lcm_kit_leaf_lcm.vo`（`qimport/` 零公理版）

### 5.1 新建文件：`D:\ComplexAnalysis\attn\rcarrier-close-20261202\bridge\rcarrier_wall_closed.v`

> **设计策略**：直接在纯 `N`/`Z` 载体完成全部有限带 `[121, 25000)` 证明，**完全不经由 `nat` 幂与 `hl_lcm_upto`**，既避免大 `nat` 展开卡顿（如 `3001`/`25000` 的 `xfer_Z_of_nat_*` 模板），又缩短约 100 行代码。

#### 模块分段与精确引理清单（总计：自包含版 **~475 行**；若拆分复用 fold 叶则 `bridge/rcarrier_wall_closed.v` 仅 **~185 行**）

1. **Section 0 — 依赖与扫描/折叠底座（约 290 行，直接吸收自 `cwb_wall_psi_lcm_bridge.v:137-213, 318-560, 619-671`；若先单编 `xfer_fold` 叶则此处 0 行）**
   - `Require Import cp89n_div_kit cp89c_s6_leaf_ppow cp89c_s6_leaf_fseg_upper_data cp89c_s6_leaf_fseg_upper cwb_cp89_lnkit cwb_wall_xfer_cap_data cwb_wall_xfer_proofs cp89_lcm_kit_leaf_lcm.`
   - `Local Opaque events_scaled cp89f_scan cp89f_sum_cu cp89f_walk.`（防 9,700 事件列表被 kernel delta 展开！）
   - `gen_sumZ`, `gen_scanZ`, `xfer_capf`, `xfer_cntf`, `xscanA`, `xcnt` 及 `gen_scanZ_app/all_le/all_gt/step_none`
   - `xfer_lcm_jump`, `xfer_scanA_at_event`, `xfer_fold_ok`, `xfer_fold_base1`, `xfer_fold_step`, `xfer_fold_bounded_N : forall m : N, (1 <= m)%N -> (m <= 99999)%N -> (cp89n_div_kit.lcm_upto m ^ 128 <= 2 ^ xscanA events_scaled m)%N`
   - `xfer_cap_budget_step_Z`, `xfer_splice_fold_Z`

2. **Section 1 — 扩窗预算拼接 `[121, 25000)`（新增 ~115 行，零 `vm_cast_no_check`）**
   - `Fixpoint rc_ev_slope_ok_484 (evs : list (N * N * N * N)) (cnt : N) : bool`（6 行）
     - 每步检验 `N.leb (13 * N.succ cnt) (3 * N.max 484%N q0)`。
   - `Lemma rc_ev_slope_run_484_true : rc_ev_slope_ok_484 events_scaled 0%N = true.`（2 行，`Proof. vm_compute. reflexivity. Qed.`）
   - `Lemma rc_ln2_margin_pin_484 : (12 * Qnum ln2_lo <= 128 * (78 * Qnum ln2_lo - 54 * Z.pos (Qden ln2_lo)))%Z.`（3 行，`Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.`）
   - `Lemma rc_pin_c41u_Z : (Qnum Lplus_cert * 52 < 54 * Z.pos (Qden Lplus_cert))%Z.`（3 行，`Proof. vm_compute. reflexivity. Qed.`）
   - `Lemma rc_ev_slope_sound_484 : forall evs cnt x, cp89_data_sortedN (map xfer_fst4 evs) = true -> rc_ev_slope_ok_484 evs cnt = true -> (484 <= x)%N -> (13 * cnt <= 3 * x)%N -> (13 * (cnt + xcnt evs x) <= 3 * x)%N.`（28 行，与 `xfer_ev_slope_sound` 同构）
   - `Lemma rc_cnt_bound_121 : forall n : N, (121 <= n)%N -> (n < 25000)%N -> (Z.of_N (xcnt events_scaled (4 * n)) * 13 * Qnum ln2_lo <= Z.of_N n * 128 * (78 * Qnum ln2_lo - 54 * Z.pos (Qden ln2_lo)))%Z.`（18 行：由 `13 * xcnt(4n) <= 3 * (4*n) = 12*n` 乘 `Qnum ln2_lo` 直接接 `rc_ln2_margin_pin_484`，无需 `3` 倍扩约）
   - `Lemma rc_seg_scan_Z_121 : forall n : N, (121 <= n)%N -> (n < 25000)%N -> (Z.of_N (cp89f_scan events_scaled (4 * n)) * 13 < 54 * Z.of_N n * Z.of_N cp89_data_two40)%Z.`（25 行：直接调用 `psi_upper_finite_segment (N.to_nat (4 * n))` — `4*121 = 484 >= 114`、`4*n < 100000` 由 `lia` 经 `N2Nat.inj_le/lt` 一步得证 — 再经 `rc_pin_c41u_Z` 转 `54/13`；完全绕开硬编码 `3001` 的 `cwb_wall_cp89_fseg_41.v`）
   - `Lemma rc_budget_N_121 : forall n : N, (121 <= n)%N -> (n < 25000)%N -> (xscanA events_scaled (4 * n) <= 768 * n)%N.`（30 行：拼合 `xfer_splice_fold_Z` + `rc_seg_scan_Z_121` + `rc_cnt_bound_121`，与 `xfer_budget_N` 代数同构）

3. **Section 2 — 纯 `N` 幂次消去与 `lcm_upto` 对齐，闭合 `[121, 25000)`（新增 ~35 行）**
   - `Lemma rc_pow_base_le_N : forall a c b : N, (0 < b)%N -> (a ^ b <= c ^ b)%N -> (a <= c)%N.`（10 行，由 `N.pow_lt_mono_l` 反证）
   - `Lemma rc_lcm_upto_eq : forall m : N, cp89_lcm_kit_leaf_lcm.lcm_upto m = cp89n_div_kit.lcm_upto m.`（8 行：`induction m using N.peano_ind` + `cp89_lcm_kit_leaf_lcm.lcm_upto_succ` + `cp89c_s6_leaf_ppow.cp89_lcm_upto_succ`）
   - `Theorem rcarrier_wall_64_121_25000 : forall n : N, (121 <= n)%N -> (n < 25000)%N -> (cp89_lcm_kit_leaf_lcm.lcm_upto (4 * n) <= 64 ^ n)%N.`（12 行：`(lcm(4n))^128 <= 2^(xscanA(4n)) <= 2^(768*n) = (2^(6*n))^128 = (64^n)^128` → `rc_pow_base_le_N`）
   - `Theorem rcarrier_wall_121_25000 : forall n : N, (121 <= n)%N -> (n < 25000)%N -> (cp89_lcm_kit_leaf_lcm.lcm_upto (4 * n) <= 65 ^ n)%N.`（5 行：`N.le_trans` + `N.pow_le_mono_l 64 65 n`）

4. **Section 3 — 全带 $n \ge 121$ 合流接口与外尾胶水（新增 ~40 行，待外尾 `wall_S_rs12` 落地即秒接）**
   - `Lemma rc_hl_to_kit_lcm : forall n : nat, N.of_nat (hl_lcm_upto n) = cp89_lcm_kit_leaf_lcm.lcm_upto (N.of_nat n).`（~15 行，复用 `xfer_nat_lcm_transfer` + `rc_lcm_upto_eq`）
   - `Theorem rcarrier_wall_of_outer_rs12 : wall_S_rs12_form -> forall n : N, (121 <= n)%N -> (cp89_lcm_kit_leaf_lcm.lcm_upto (4 * n) <= 65 ^ n)%N.`（~20 行：
     - `destruct (N.lt_ge_cases n 25000%N)`（或按 `3001%N` 切分，两者均可，按 `25000%N` 切分则连外尾也只需证明 `n >= 25000`！）：
     - 左支：`exact (rcarrier_wall_121_25000 n H121 Hlt)`.
     - 右支：由 `wall_S_rs12 (N.to_nat n)` 得 `hl_lcm_upto (4*k) * B^k <= M^k`；因 `M = 65*B - 1233 <= 65*B`（`cwb_wall_cp89.v:124`），得 `M^k <= (65*B)^k = 65^k * B^k`，消去 `B^k > 0` 得 `hl_lcm_upto (4*k) <= 65^k`，经 `rc_hl_to_kit_lcm` 升回 `N` 载体！）
   - `Theorem rcarrier_wall_closed : forall n : N, (121 <= n)%N -> (cp89_lcm_kit_leaf_lcm.lcm_upto (4 * n) <= 65 ^ n)%N.`（~5 行，待上游 `wall_S_rs12` / 外尾 `n >= 25000` 闭合后一行实例化：`exact (rcarrier_wall_of_outer_rs12 wall_S_rs12).`）
   - （可选附赠 `[1, 121]` 拼接：若同时并入 `work/cp89_wall.v:203` 的纯 `N` 引理 `wall_direct_121` — 注意 `wall_direct_121` 本身亦已 `Closed under the global context` — 可直接得到 `forall n : N, (1 <= n)%N -> ...`！）

---

## 六、验收门禁清单（供后续编译施工席执行）

1. **编译**：使用 `D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin/coqc`（9.3.0）经温控包装执行，无 `matches several files in path`、rc = 0、`.vo` 魔数 `43 6f 71 21`。
2. **公理审计**：驱动文件对 `rcarrier_wall_64_121_25000`、`rcarrier_wall_121_25000`、`rcarrier_wall_of_outer_rs12`（及外尾落地后的 `rcarrier_wall_closed`）执行 `Print Assumptions`，逐项输出字面 **`Closed under the global context`**（零 `Reals` 四公理）。
3. **内核复验**：`coqchk -bytecode-compiler yes` 覆验整条传递闭包通过。
