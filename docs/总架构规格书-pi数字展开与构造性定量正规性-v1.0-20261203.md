# 《总架构规格书 v1.0》 · $\pi$ 数字展开与构造性定量正规性

> **文档编号**：`CW-ARCH-NORM-PI-v1.0-20261203`（含独立对抗复核 B1–B5 彻底闭环修订）  
> **落盘路径**：`D:\ComplexAnalysis\attn\跨线资产\分析与工单\总架构规格书-pi数字展开与构造性定量正规性-v1.0-20261203.md`  
> **基准目标仓**：`ConstructiveWorld-Set`（`D:\ComplexAnalysis\ConstructiveWorld-Set\ConstructiveWorld_Live\`，Rocq 9.3.0，纯 `Set` 构造性路线 A，`CONSTRAINTS.md` v1.3 生效）  
> **上游依据**：
> 1. 先有艺定界正本：`D:\ComplexAnalysis\attn\跨线资产\分析与工单\先有艺边界勘定-pi数字展开与构造性定量正规性-20261203.md`（12 席跨生态一手定界，2026-12-03）
> 2. 共享缓存底账：`D:\ComplexAnalysis\attn\_normality_prior_art_20261203\arch_shared_cache.md`
> 3. 本轮 3 项 P0 先有艺补核实测（`G-P0-1` / `G-P0-2` / `G-P0-3`，100% 闭合）
> 4. 本轮 5 构件（`C0`–`C4`）16 项架构深度校验实测（`V-C0-1..V-C4-3`）与确定性 Python 机算复核底账
> 5. 仓内强制宪章：`D:\ComplexAnalysis\ConstructiveWorld-Set\CONSTRAINTS.md`（v1.3，2026-12-01）  
> **产出纪律**：本规格书编写全程**零 Coq/Rocq 编译、零改码、零 `git` 写操作**；所有数学与算法规格均严格锚定上述 8 席实测与确定性机算证据，可直接作为后续 Phase A / B / C 施工波派单母本。

---

## §0 执行总览与 P0 先有艺补核终裁

### 0.1 一句话总验收结论

3 项 P0 先有艺残项（`G-P0-1` / `G-P0-2` / `G-P0-3`）已 100% 实测清零，C0–C4 五构件终判稳定锁定为 **`0 已有 / 4 接近 (C0, C1, C2, C3) / 1 新 (C4)`**（C4 全证明助手生态「零命中」纯度彻底固化）；全项目拆解为 **24 个严格无环（DAG）独立叶 `.v` 模块、预估总规模 ~5,990 行（区间 5,510–6,470 行）**，16 项核心数学与算法校验（`V-C0-1..V-C4-3`）及独立对抗复核检出的 5 项阻断级硬伤（`B1`–`B5`：C1/C3 进位燃料误差因子对齐、O1 正阶与真阶最小性、C3 消除 `S02.real_le` 强析取与 C4 `pro_target_approx` 类型闭合、C1 清除语句面 `Prop` 及收敛一元 `nat` 边界、O1/O3 升级为消费 O2 放大爆破与调和发散的两层定量障碍分离）已全部以精确机算与源码实核彻底闭环，具备按 Phase A / B / C 分波派单落地的工程就绪条件。

### 0.2 三项 P0 先有艺补核终裁表（全部清零，0 P0 残留）

| 补核编号 | 核查对象与取证方式 | 一手实测核心发现 | 三态影响 | 强制措辞与边界修正（覆盖先有艺总卷对应条目） |
|---|---|---|---|---|
| **G-P0-1** | `metasecdev/math-proofs`（`main` 分支完整递归树 + `MahlerSharp7b.lean`、`PiDigitStructure.lean`、`BBPMu570b.lean`、`MahlerSharpAllQ7.lean` 静态源码核验；未本地运行 Lean 编译） | ① **未**显式证出「无理测度 $\to$ 显式 $0/(b-1)$-游程上界」，**完全不含**临界指数/前缀周期块长度上界；② `MahlerSharp7b`（$q=16^k$, $\mu=570, C=2^{-7182802}$, 经典三公理）在源码中**仅用于 BBP 进位护栏**（`BBPMu570b`: `g >= 570*n + 1795711`）；③ `PiDigitStructure` 仅凭定性 `irrational_pi` 建立 16 进制 `noncomputable` `Nat.find` 游程-距离双边等价（`zfBlock_iff_dist`/`piDist_run`/`piNeed_bounds`），未导入无理测度文件，但两块经典零件仅差一步代数拼接即可导出弱线性 16 进制游程界；④ **新增重要发现**：`MahlerSharpAllQ7.lean`（本文件零 `sorry`，经典三公理）已证明全分母 $q\ge 2$ 有效界 `PiEffectiveMeasure 570 (1/2^9095658)`；⑤ 全仓零文件涉及 normality / Stoneham / Weyl / shadowing / Hypothesis A。 | **C1 维持 `接近`**（不降级为 `已有`，亦不升回 `新`）；C0/C2/C3/C4 **零冲击** | **两处强制修正**：<br>(a) **废止**先有艺总卷 §2.2 L79 与 NF-07 中「公开已验证代码中尚未检出无 `sorry` 的有限 $\mu(\pi)$ 机器证明」的过宽断言——改述为：Lean 4 独立仓 `metasecdev/math-proofs`（`MahlerSharpAllQ7.lean`，经典三公理）已给出全分母有效界 $\mu(\pi)\le 570$（常数 $2^{-9095658}$），而 Rocq/Coq 与 Isabelle AFP 对 $\pi$ 仍止于定性无理性；我方优势在于零公理纯 `Z`/`Q` + 锐界 $\mu(\pi)\le 7.1032$（及 `piu_zz_e_carrier` $\mu=8$）+ 任意进制通用参数化三联界 + 可提取见证。<br>(b) **严禁宣称**「全生态无人形式化 `0`/`(b-1)`-游程与最近整数距离等价」；准确引述 `metasecdev` 为经典 `noncomputable` 16 进制游程-距离-护栏桥（仅用定性 `irrational_pi`，无显式游程上界、无临界指数/周期块界、不可提取）及将 Mahler $\mu=570$ 专用于 BBP 护栏。 |
| **G-P0-2** | `CaptainSude/xi-normality`（`README`、`Challenge.lean`、`XiNormality.lean`、`Audit.lean` 及 `XiNormality/{Definitions,Weyl,Cylinder,Transfer,FinalAssembly}.lean` 全量源码抓取） | ① `README` 明确声明 Lean 仅形式化定性二进制正规性，论文中的 quantitative discrepancy bound 尚未形式化；② `Audit.lean` `#guard_msgs` 证实全部主定理依赖 Lean 经典三公理 `[propext, Classical.choice, Quot.sound]`；③ `Definitions`/`Weyl`/`Cylinder`/`Transfer` 全部对外均布与正规性接口均为**经典定性 `Filter.Tendsto`**（`empiricalCircle_tendsto_uniform`、`circleArc_frequency_tendsto_of_fourier`、`orbit_fourier_tendsto_of_truncation`、`BinaryNormal`）；内部辅助界（`truncation_error_le`、`prefix_polynomial_bound`）在进入上游接口时定量信息全部丢弃；④ 源码仅处理单一无条件常数 $\xi$（Dibag 双级数，Stoneham 谱系近亲），无无理测度，无 Hypothesis A / 障碍对照。 | **C0 / C1 / C2 维持 `接近`，C4 维持 `新`**（护城河坐实，三态零冲击） | **两处精准收窄**：<br>(a) **C0 收窄**：严禁宣称「跨助手首例 Weyl 准则形式化或截断轨道 shadowing」（`xi-normality` 已在 Lean 4 完成经典定性 Weyl 准则与定性截断迁移）；我方 C0 严格锚定为「零公理纯 `Set` 构造性 + 显式定量偏差界（`EquidistModulus`/`NormalModulus`）+ 定量环面 `shadowing` 脊柱」。<br>(b) **C2 收窄**：严禁泛称「跨助手首例类 Stoneham / 非 Champernowne 显式常数正规性」；精确区分点在于「零公理纯 `Z`/`Q` `Set` 构造性 + 显式定量收敛模量 + 可提取无符号流」对照对方「经典三公理 + 定性 `Filter.Tendsto`（定量界未形式化）」。 |
| **G-P0-3** | `Mira-acc` 目标 Gist `ea2791119de611279237096e35cbc976` + 续篇 Gist `79be9a5d4aa54a9df41e702c4f3113ea` + `Mira-acc` 全部 4 个公开仓 + 关联组织 `Mira-Cult/math` 全量 17,029 路径树（经 GitHub REST API 完整零截断拉取，闭合网页直连超时盲区） | ① 目标 Gist（529,786 字节 / 9,811 行）与续篇 Gist（594,769 字节 / 13,065 行）**零证明助手代码**（`lean4`/`Mathlib`/`Rocq`/`Coq`/`Isabelle`/`sorry` 全 0 次），正文多处明言 `"It is not a Lean formalization"`（L1174）与 `"not a certificate of mathematical correctness"`（L3）；② S06 命中的 `"Radix-orbit equivalence, perturbed radix orbits, and Hypothesis A"` 原文实为 L5383 对 Lagarias (2001) `arXiv:math/0101055v2` 的文献条目注释；③ `Mira-acc` 唯一 Lean 仓为 `cvp`（GapCVP NP-hardness），`Mira-Cult/math` 仅含序数与图灵机，全量零正规性/BBP/Stoneham/Bailey–Crandall 代码。 | **C4 终判 `新` 彻底固化**（全生态零命中纯度 100% 坐实）；C0/C1/C2/C3 **零冲击** | 将先有艺总卷 §2.5 与 §3.2 中 `Mira-acc` 疑点**正式注销**（非形式化 AI 数学笔记，不属于形式化先有艺）；P0 残项清零。 |

### 0.3 锁定护城河、论文主线与剪枝红线

1. **最终不可复制护城河（五件闭合脊柱）**：
   - **顶层皇冠（C4 + C0）**：全证明助手生态**首例**形式化 Bailey–Crandall 条件正规性定理（$\pi$ 16 进制与 $\ln 2$ 2 进制），且以**零公理纯 `Z`/`Q` `Set` 层定量环面 `shadowing` 脊柱**传递显式收敛模量（`EquidistModulus -> NormalModulus`），并在同一抽象动力记录 `PerturbedRadixOrbit` 下并列机证 **Stoneham 成功（O1） vs BBP 障碍（O2/O3 $\to$ `Empty_set`）**。
   - **左翼硬证（C1）**：消费 `piu_mu_criterion` 的零公理纯整数幂任意进制通用三联界（双侧 $0/(b-1)$-游程线性界 + 前缀周期块/临界指数界 + 零 `Obj.magic` 可提取「下一不同位」见证），零前提接入无条件 $\sqrt{3}$ 旗舰实例并即插即用对接 $\mu(\pi) \le 7.103206$ / $\mu(\pi) \le 8$，反向为 C3 提供全定义停机护栏。
   - **右翼双柱（C2 + C3）**：
     - **C2**：Rocq/Coq 与同行评审生态首例、全生态首个**零公理纯 `Z`/`Q` 显式定量收敛模量** Stoneham $\alpha_{2,3}$ 正规性（采用全构造性定量 $L^2$ 热点定理，零测度论、零遍历论、零 Korobov 复指数和），直接作为 C4 非空真黄金正例。
     - **C3**：全生态首个**零 $\sqrt{2}$、零定积分、零求导、零 `Stdlib.Reals`/`Coquelicot`** 的纯 $\mathbb{Q}[i]$ $\bmod 8$ 幂级数分组零公理 BBP 证明，配套 C1 守卫全定义停机（无 `option`）且经 `gate6`/`gate7` 认证的**零 `Obj.magic` 独立可运行 OCaml 十六进制位抽取器**。
2. **坚决剪枝红线（沿用先有艺总卷 §4.2）**：不与 `thery/Plouffe` 卷 $10^6/10^9$ 位核内算力榜单；不重造测度论遍历论与冗余有符号实数库；不跟进 Lean 4 上游经典新常数无理测度竞赛；不做 Champernowne / 双 Stoneham 和横向扩题；严格遵守先有艺总卷 §2.6 伪坐标黑名单与 §4.3（叠加本节 4 条 P0 修正后）审稿措辞红线。

### 0.4 总师跨席统一架构裁决（H1–H5）

本规格书在合卷 5 席并行校验成果时，裁决并统一了以下 **5 项跨席接口与数学纠偏事项**，作为后续施工波强制准绳：

| 裁决号 | 跨席冲突 / 已截获陷阱 | 总师统一裁决（强制执行） |
|---|---|---|
| **H1 · 载体统一与 `Prop` 零渗透** | ① C0/C1/C3 采用零 `Prop` 载荷的单态布尔反射 `BoolEq`，而 C2/C4 草稿沿用了内嵌 `Prop` 的 `QleT`（触发 `CONSTRAINTS.md §2` Channel ③ 风险）及 `S01_BaseRing` 非范式载体；② C1_03 初稿在顶层导出 `c1_from_piu_mu_criterion` 暴露了裸 `Prop` `(1 <= q)%nat` 与历史 `piu_mu_*` 载体（对抗复核 B4(a)）。 | 全项目 24 个新建模块统一以 **`C0_SetOrderQ.v` 的纯 `Set` 无参数单态载体**（`BoolEq`, `QleS`, `QltS`, `QeqS`, `ZleS`, `ZltS`, `ZeqS`, `ZneS`, `NleS`, `NltS`, `NeqS`, `NatLeS`, `prod`, `sum`, `sigT`, `Empty_set`）为唯一规范载体；`C1_01..04` **彻底零导入 `piu_mu_criterion`**，将历史 `piu_mu_MuBound` 消费下沉并隔离至 `C1_05_Instances_Sqrt3_Pi.v` 专用非运行证明桥（语句面全用 `NatLeS 1 q`/`QltS`/`QleS`，零裸 `Prop`）；`C3` 仅在证明桥模块中**消费** `S03`/`S07`/`S10`/`S11` 既有严格 `real_lt` 定理（绝不使用构造性强析取 `S02.real_le`，且运行时核 `C3_BBPExtractorN.v` 零依赖 `S01..S15`）。 |
| **H2 · 索引与轨道统一（防 `nat` 逃逸）** | 各席并行拟定时步序索引略有分歧（C0 用 `N`，C1 用 `N`/`Z`，C2 用 `Z`/`positive` + 级数阶 `nat`，C4 用 `nat`）；且 C1_04 初稿导出 `c1_next_*_nat` 对 `c1_run_cap_N` 直接调 `N.to_nat` 留有一元 `nat` 爆炸通路（对抗复核 B4(b)）。 | 对外脊柱与全部提取入口统一采用**二进制 `N`**（`QReal`, `DigitStream : N -> N`, `EquidistModulus (u : N -> Q)`, `NormalModulus`, `ShadowingModulus`, `c1_next_diff_digit_N`, `c1_next_period_break_N`）；撤除无界 `*_nat` 提取入口（仅留小下标受限推论且排除于大参数提取之外）；`C2` 内部按 `Z`/`positive` 证明（仅级数阶 $K$ 用浅层 `nat`），尾端薄适配至 `C0`；`C4` 的 `PerturbedRadixOrbit` 统一对外导出 `pro_orbit : N -> Q` 且以完整类型闭环的 `pro_target_approx` 精确衔接 `C0_Shadowing`（B3(b)）。 |
| **H3 · 跨席依赖命名对齐与 DAG 无环裁定** | C4 并行草稿引用了临时模块名（如 `C0_03_TorusShadowing`、`C3_01_Qi_BBP_Identity`、`C2_03_Stoneham_NormalModulus`），且需核验 C2 与 C4 间无循环依赖。 | 全线固定 §1.2 所示 24 个正式文件名；将 `Stoneham_05_PerturbedOrbitBridge.v` 明确置入 `(Stoneham_01, Stoneham_04, C4_01_PerturbedRadixOrbit)` 之后、`C4_04_Obstruction_Stoneham_vs_BBP.v` 之前，形成严格无环 DAG。 |
| **H4 · 拦截修正 4 处致命数学与逻辑陷阱** | ① **C2 陷阱**：第 $K$ 块单周期占比 $T_K/N \in (2/9, 2/3]$ 永不趋于 0；② **C0/C4 陷阱**：BBP($\ln 2$) 在 $n=4$ 即发生 $0/1$ wrap-around，欧氏距离界为**假命题**；③ **C4 陷阱**：BBP($\pi$) 净驱动 $P(n) = \Theta(1/n^2)$ 尾和**收敛**；④ **对抗复核 B2/B5**：初稿 `ZeroWindowPrimRootSpec` 漏正阶约束（退化 `ord=0` 致 O3 逻辑断裂）且 O3 未消费 O2 定量结果。 | ① C2 采用**构造性定量 $L^2$ 热点定理**；② C0 与 C4 统一采用纯 `Q` **环面距离** `Qdist_torus`；③ C4 升级 O1 为含**正阶 + 真乘法阶最小性 + 大阶原根密度 + 块正密度 + 容忍任意 $\theta>0$ 动力学放大扰动 $\mathcal{A}(P,M_k,L_k)\le\theta$** 的 `ApproxZeroWindowPrimRootSpec`（附 O1-bridge 周期跟踪定理），构建两层非玩具障碍分离：Layer 1（未放大尾质量 `UnamplifiedTailMassSpec` 由 O2-a 调和倍增发散证伪 BBP($\ln 2$)），Layer 2（O3 必须消费 O2-a/O2-b 广义动力学放大爆破 $b^{L-1}r_M>\theta$ 证伪 BBP($\ln 2$) 与 BBP($\pi$)）。 |
| **H5 · 拦截修正脚本假阴性、燃料误差因子与 `real_le` 障碍** | ① 主会话机算 #1 两项 `False`（漏乘因子 2 与负余数向零截断）；② `Set/piu_mu_criterion.v:154-180` 结论指数为 $q^{\sigma+\tau}$、分母为 `q : nat` 且与 Main 仓 `dval` 参数倒置；③ **对抗复核 B1 & B3(a)**：初稿 `c1_pi_hex_carry_fuel_*` 遗漏 C3 线性定点误差因子 $32(4n+4M+5)$ 致全 $n\ge 0$ 恒失败且与 C3 自相矛盾；`PiNon16AdicGuard` 用 `S02_CauchyComplete.v:586-587` 强析取 `real_le := Or real_lt real_eq` 无法由 C1 `QleS` 无 LLPO 推出。 | ① C3 已以 Python `Fraction` + 无符号平移掩码 `xhat` 复核 100% 纠偏；② C1/C3 统一锁定严格盈余进位燃料：`zz71032`（ZZ2020）取 `7*(n+1)+9`（$\min \Delta\log_{16}=+0.5960$）、`zz8`（$\mu=8$/raw `piu_mu`）取 `8*(n+1)+9`（$\min \Delta\log_{16}=+0.6789 / +0.5757$）、`hcage` 取 `10*(n+1)+9`（$\min \Delta\log_{16}=+0.1414$），全部对一切 $n\ge 0$ 严格留有正有理间隙，从而直接无 LLPO 地构造 **`PiNon16AdicGuard` 严格 `real_lt`**（彻底弃用 `S02.real_le`）；③ `Set/piu_mu_criterion.v` L158/173 同步标记为仅在接入 `piu1932_uncond_zz` 时按 `CONSTRAINTS.md §1.6` 附迁移账本微修。 |

---

## §1 全局模块拓扑图与依赖清册

### 1.1 全局分层 DAG 拓扑图（24 个独立叶 `.v` 模块，零环、零扰动现有基座）

```text
                      ┌──────────────────────────────────────────────────────────┐
                      │  现有 ConstructiveWorld-Set 基座（只读零改动）           │
                      │  • Stdlib (QArith/ZArith/NArith/PArith/Bool/List/Lia/Lqa)│
                      │  • S01..S03, S07, S10, S11, LW3ExclusionCalc, mach_fold_*│
                      │  • piu_mu_criterion, piu_zz_constants                    │
                      │  • UpReqSqrt3Irrational, UpReqLn2Irrational              │
                      └──────┬───────────────┬──────────────┬───────────────┬────┘
                             │(Stdlib only)  │(C1 消费)     │(C3 证明桥消费)│(C4_02 消费)
                             ▼               │              │               │
┌─────────────────────────────────────────┐  │              │               │
│          [C0 共享脊柱 · 4 叶]           │  │              │               │
│  C0_SetOrderQ ──► C0_DigitStream        │  │              │               │
│                         │               │  │              │               │
│                         ▼               │  │              │               │
│               C0_EquidistNormal         │  │              │               │
│                         │               │  │              │               │
│                         ▼               │  │              │               │
│                   C0_Shadowing          │  │              │               │
└──┬────────────┬─────────┴────────┬──────┘  │              │               │
   │            │                  │         │              │               │
   ▼            │                  ▼         ▼              │               │
┌───────────────┼─────────────┐  ┌───────────────────────┐  │               │
│ [C2 Stoneham  │  主体 4 叶] │  │   [C1 左翼 · 5 叶]    │  │               │
│ Stoneham_01   │             │  │ C1_01_SetOrderCore    │  │               │
│ Stoneham_02   │             │  │ C1_02_BaseBExpansion  │  │               │
│ Stoneham_03   │             │  │ C1_03_DiophantineRun  │  │               │
│ Stoneham_04   │             │  │ C1_04_ExtractWitness  │  │               │
└──────┬────────┼─────────────┘  │ C1_05_Inst_Sqrt3_Pi   │◄─┘               │
       │        │                └───────────┬───────────┘                  │
       │        │                            │(C1 停机守卫)                 │
       │        │                            │              ▼               │
       │        │                            │   ┌───────────────────────┐  │
       │        │                            │   │   [C3 BBP · 6 叶]     │  │
       │        │                            │   │ C3_QiRing             │  │
       │        │                            │   │ C3_QiExpLog           │  │
       │        │                            │   │ C3_BBPIdentity ───────┼──┼──┐
       │        │                            │   │                       │  │  │
       │        │                            │   │ C3_BBPExtractorN      │  │  │
       │        │                            │   │   (仅 Stdlib! 零 S 系)│  │  │
       │        │                            ▼   │         │             │  │  │
       │        │                            └──►│ C3_BBPCorrectness     │  │  │
       │        │                                │         │             │  │  │
       │        │                                │ C3_BBPExtract (OCaml) │  │  │
       │        │                                └───────────────────────┘  │  │
       │        ▼                                                           │  │
       │   ┌────────────────────────────────────────────────────────────────┼──┼──┐
       │   │                  [C4 皇冠整合翼 · 4 叶 + Stoneham_05]          │  │  │
       │   │  C4_01_PerturbedRadixOrbit                                     │  │  │
       │   │     ├──► C4_02_BC_Ln2_CondNormal ◄─────────────────────────────┘  │  │
       │   │     ├──► C4_03_BC_Pi_CondNormal  ◄────────────────────────────────┘  │
       └──►│     ├──► Stoneham_05_PerturbedOrbitBridge (连 Stoneham_01,04)        │
           │     └───────────────┬──────────────┬─────────────────┘               │
           │                     ▼              ▼                                 │
           │            C4_04_Obstruction_Stoneham_vs_BBP (O1 / O2 / O3)          │
           └──────────────────────────────────────────────────────────────────────┘
```

### 1.2 全项目 24 个独立叶 `.v` 文件清册

> **单叶行数帽规定**：除 `C3_QiExpLog.v`（~520 行，含 `list Q` 形式导数 + 优级数 + 二维柯西积分裂；施工时若编译耗时超预期可平滑拆为 `C3_QiPolyLog.v` ~250 行与 `C3_QiEulerSplit.v` ~270 行）外，全部单叶严格控帽 **$\le 420$ 行**。

| # | 构件 | 模块文件名（独立叶） | 精确模块依赖边（新建模块） | 现有 Set 仓接口锚（只读） | 预估行数 | 核心职责与可提取交付面 |
|---:|:---:|---|---|---|---:|---|
| 1 | **C0** | `C0_SetOrderQ.v` | 无（根叶） | 仅 `Stdlib` (`QArith`, `Qabs`, `Qround`, `ZArith`, `NArith`, `PArith`, `Bool`, `Lia`, `Lqa`)；**零 `S01..S15`** | 160<br>*(140–180)* | 全项目唯一纯 `Set` 布尔反射载体 `BoolEq`/`QleS`/`QltS`/`QeqS`/`ZleS`/`ZltS`/`ZeqS`/`ZneS`/`NleS`/`NltS`/`NeqS`/`NatLeS`、`qpow2_neg`、`Qdist_torus`、`Qceil_ratio_N`、单态柯西实数 `QReal` |
| 2 | **C0** | `C0_DigitStream.v` | `C0_SetOrderQ` | 仅 `Stdlib` | 250<br>*(220–280)* | `V-C0-1`：`NonBadicWitness`、$O(1)$ 位宽 `nbw_prec`、零 LPO 确定性 `scaled_floor`/`digit_at`/`DigitStream`/`word_at`、高精稳定性/唯一性/区间不变式/字块-轨道等价、`IrratMeasureWitness -> NonBadicWitness` 适配器 |
| 3 | **C0** | `C0_EquidistNormal.v` | `C0_SetOrderQ`, `C0_DigitStream` | 仅 `Stdlib` | 230<br>*(200–260)* | `V-C0-2`：二进制计数 `count_lt`/`count_lt_acc`（尾递归）/`count_word`、`QOrbitOk`、一致星偏差模量 `EquidistModulus`、`NormalModulus`、`grid_to_star_disc`、`star_disc_to_interval`、正规性 $\leftrightarrow$ 均布性双向无损互化 |
| 4 | **C0** | `C0_Shadowing.v` | `C0_SetOrderQ`, `C0_DigitStream`, `C0_EquidistNormal` | 仅 `Stdlib` | 220<br>*(190–250)* | `V-C0-3`：环面 `ShadowingModulus` + 线性适配器、防 0/1 跨界泄露四情形证明、$\delta=\varepsilon/4$ 闭式模量 `shadow_modulus_N0`、`shadowing_preserves_equidist`、直连推论 `shadowed_orbit_implies_normal` |
| 5 | **C1** | `C1_01_SetOrderCore.v` | `C0_SetOrderQ` | 仅 `Stdlib` | 140 | 复用 `C0_SetOrderQ` 载体、`Q` 稠密性构造桥（`Qlt_le_dec`）、纯 `Z.pow` 单调消去引理、精确 `ceil_log_b_Z` 与通用 `Z.log2` 上界 `c1_log2_cap_Z` 证明 |
| 6 | **C1** | `C1_02_BaseBExpansion.v` | `C1_01_SetOrderCore`, `C0_DigitStream` | 仅 `Stdlib` | 220 | 任意进制 `C1_BaseBStream`（附由 `C0.DigitStream` 自动构造的适配函数）、前缀整数 $P_N$ 递推、零无穷级数有限恒等式（0-游程 / $(b-1)$-游程 / 周期块有限裂项） |
| 7 | **C1** | `C1_03_DiophantineRunBounds.v` | `C1_01_SetOrderCore`, `C1_02_BaseBExpansion` | **仅 `Stdlib`**（零 `piu_mu_criterion` 依赖、零 `Prop` 语句） | 260 | `V-C1-1/2/3`：`C1_DiophantinePowerBound` 纯二进制接口、双侧游程无 `log` 精确整幂界与线性界、周期块/临界指数界、C3 进位保护分离下界 `c1_carry_guard_sep` 与严格正余量引理 `c1_carry_guard_sep_strict` |
| 8 | **C1** | `C1_04_ExtractableWitness.v` | `C1_01..03` | 仅 `Stdlib` | 220 | `V-C1-3`：`positive` 结构二分扫描器 `c1_scan_diff_pos` / `c1_scan_pbreak_pos`（栈深 $O(\log L_{\max})$）、解耦运行时核 `c1_find_diff_digit_N`、纯二进制 `N` 可提取见证 `c1_next_diff_digit_N` 与 `c1_next_period_break_N`（零 `N.to_nat` 爆炸） |
| 9 | **C1** | `C1_05_Instances_Sqrt3_Pi.v` | `C1_01..04` | `UpReqSqrt3Irrational` (`is3_no_sqrt3`), `piu_zz_constants`, `piu_mu_criterion`（隔离式非运行证明桥） | 200 | 零假设无条件 $\sqrt{3}$ 旗舰可运行实例（$E=1,\tau=1,M=4$）、纯 `Set` 语句面历史证明桥 `c1_from_piu_mu_criterion`（仅证不跑）、$\pi$ 三档严格盈余 C3 进位保护燃料 `c1_pi_hex_carry_fuel_zz71032/zz8/hcage` |
| 10 | **C2** | `Stoneham_01_DefAndNonBadic.v` | `C0_SetOrderQ`, `C0_DigitStream` | 仅 `Stdlib` | 260 | `V-C2-1`：$\alpha_{2,3}$ 纯 `Q` 柯西流、通分范式 $P_K / (3^K 2^{3^K})$ 避免分母膨胀、$P_K \equiv 1 \pmod 3$、几何尾项双边紧界、$[3^K, 3^{K+1}-1]$ 精确零进位定理 `stoneham_floor_exact`、初等 `NonBadicWitness 2%N` |
| 11 | **C2** | `Stoneham_02_PrimRootMod3Pow.v` | `C0_SetOrderQ` | 仅 `Stdlib` | 300 | `V-C2-2`：纯 `Z`/`N` 提升引理（恒守 $q_k \equiv 1 \pmod 3$）、极大真因子排除、精确阶 $\operatorname{ord}_{3^k}(2) = 2\cdot 3^{k-1}$、约化剩余系双射、纯整数单周期字计数误差 $|3\cdot 2^w C_k(u) - 2\cdot 3^k| \le 4\cdot 2^w$（误差 $\le 4/3 < 2$） |
| 12 | **C2** | `Stoneham_03_QuantHotSpotL2.v` | `C0_SetOrderQ`, `C0_EquidistNormal` | 仅 `Stdlib` | 380 | `V-C2-3`（核心引擎）：通用构造性定量 $L^2$ 热点定理（零 `Reals`/零遍历论/零 `sqrt`/零复指数和）：纯符号二进位独立性 $\mathbb{E}_{\mathrm{unif}}[(A_M f)^2] \le w/(2M)$、平方 Cauchy–Schwarz、望远镜误差 $\le M/(2N)$ |
| 13 | **C2** | `Stoneham_04_QuantNormality.v` | `Stoneham_01..03`, `C0_DigitStream`, `C0_EquidistNormal` | 仅 `Stdlib` | 320 | `V-C2-3`（闭合）：全范围多块热点上界 $\mu_N(J_v) \le 3\cdot 2^{-L} + (3+K(4+L))/3^K$、$O(\log(w/\varepsilon))$ 闭式指数阶 `stoneham_K0` + 双轨 `stoneham_N0 = 3^{K_0}`、无条件定量正规性 `stoneham_alpha23_normal : NormalModulus 2%N` |
| 14 | **C2** | `Stoneham_05_PerturbedOrbitBridge.v` | `Stoneham_01`, `Stoneham_04`, `C4_01_PerturbedRadixOrbit` | 仅 `Stdlib` | 220 | `V-C2-4`：实例化 `pro_stoneham_23`、闭式纯 `Z` 轨道与递推等价、零缠绕严格跟踪界 $0 < x_n - y_n < 1/(n+1)$（$n\ge 3$）、指数级零驱动间隙 $2\cdot 3^k - 1$，向 C4 交付黄金正例 |
| 15 | **C3** | `C3_QiRing.v` | `C0_SetOrderQ` | `S01_BaseRing`, `S02_CauchyComplete`（仅消费既有实数界接口） | 260 | `V-C3-1(a)`：单态高斯有理环 `Qi := (Q * Q)%type`、次可乘 $\ell_1$ 范数 `qi_l1`、$z_0=(1/2,1/2)$ 满足 $z_0^8 = 1/16$、无 $\sqrt{2}$ 上界 $\|w^m\|_1 \le 2(3/4)^m$、有限块精确有理恒等式 `bbp_finite_block_id` |
| 16 | **C3** | `C3_QiExpLog.v` | `C3_QiRing` | `S03_QExp` (L1320), `S07_RealSetoidExpLog` (L1630–2525), `S10_KVQuantTrig` (L1211–1230, 2425–2431) | 520 | `V-C3-1(b)`：`list Q` 形式导数证 $(1-T)D(E_N)\equiv -E_N\pmod{T^N}$ 得 $c_0=1, c_1=-1, c_{2..N}=0$；正系数优级数 $42(15/16)^{N+1}$；纯 $\mathbb{Q}[i]$ 二项柯西积欧拉分裂主定理 `qi_exp_neg_log_euler` |
| 17 | **C3** | `C3_BBPIdentity.v` | `C3_QiExpLog` | `S07` (L2525, L6420), `S10` (L6639, L8703, L8769), `S11_TP3B5` (L1090), `LW3ExclusionCalc` (L212), `mach_fold_q`, `mach_fold_chain` (L188) | 300 | `V-C3-1(b)`：实例化 $w=1/2$ 与 $w=z_0$ 闭合 $2A=L_{1/2}=\ln 2$ 与 $4B=\pi_{\mathrm{geom}}$（零积分/零 $\sqrt{2}$/零 `mach_atan_add`）、连通 `cauchy_real_pi_leibniz` 与 `4*mach_pi_quarter`、BBP 合并项正性与精确尾界 $4/(15\cdot 16^m(8n+8m+9))$ |
| 18 | **C3** | `C3_BBPExtractorN.v` | **无**（独立纯计算核！） | **仅 `Stdlib`** (`BinNat`, `BinPos`, `PArith`, `NArith`, `List`, `Bool`)；**零 `S01..S15`/零 `Q`/零 `Real`** | 220 | `V-C3-2`（计算轨）：`bbp_pow_mod_N`、`bbp_S_fixed_N`（`N.iter` $O(\log n)$ 栈深）、单态 `BBPRes`、无符号平移掩码 `bbp_try_digit_N`、对数燃料倍增循环 `bbp_hex_digit_guarded_N`、全定义 `bbp_pi_hex_digit_N` 与自检窗 `bbp_pi_hex_window_N` |
| 19 | **C3** | `C3_BBPCorrectness.v` | `C3_BBPIdentity`, `C3_BBPExtractorN`, `C0_DigitStream`, `C1_03_DiophantineRunBounds`, `C1_05_Instances_Sqrt3_Pi` | 同 `C3_BBPIdentity` 传递 | 420 | `V-C3-2`（证明轨）：定点截断误差 $< E(n,m)/W$、`BBP_Ok` 唯一位正确性、`BBP_Retry` 推出近整数界 $|16^{n+1}\pi - p| < 32(4n+4m+5)/16^m$、消费 C1 严格 `real_lt` 守卫 `PiNon16AdicGuard`（避开 `S02.real_le` 强析取）证倍增循环必停机、桥接 `bbp_pi_qreal` 证 `bbp_hex_digit_eq_DigitStream` |
| 20 | **C3** | `C3_BBPExtract.v` | `C3_BBPExtractorN`, `C3_BBPCorrectness` | `Stdlib.Extraction` | 110 | `V-C3-3`：单命令 `Separate Extraction bbp_pi_hex_digit_N bbp_pi_hex_window_N bbp_pi_self_check`、`vm_compute` 回归锚与 OCaml 独立可执行体自检规格 |
| 21 | **C4** | `C4_01_PerturbedRadixOrbit.v` | `C0_SetOrderQ`, `C0_DigitStream`, `C0_EquidistNormal`, `C0_Shadowing` | 仅 `Stdlib`（零 `S01` 依赖） | 180 | `V-C4-1/2`：抽象动力接口 `PerturbedRadixOrbit`（$x_0=0, \alpha_{\mathrm{eff}}=\sum r_k/b^{k+1}$ + 完整 `pro_target_approx` 与 `pro_target_from_partial_sum` 构造器）、规范轨 `pro_orbit` 与 `Qred` 计算轨 `pro_orbit_exec`、模 1 部分和恒等式、通用环面跟踪定理、条件正规性通用函子 `pro_equidist_to_normal` 与一步左移引理 `equidist_shift_left_1` |
| 22 | **C4** | `C4_02_BC_Ln2_CondNormal.v` | `C4_01_PerturbedRadixOrbit` | `UpReqLn2Irrational` (L127–292 `ln2i_x`/`ln2i_gsum`/`ln2i_hsum_lt`) | 170 | `V-C4-2`：实例化 `pro_bbp_ln2`（$b=2, r_n=1/(n+1)$）、以 `Z.pow` 桥接 `ln2i_t` 一元幂、证锐尾界 $2^n \cdot \mathrm{ln2i\_gsum}(n,K) < 1/(n+1)$、导出 `bc_ln2_conditional_normality` |
| 23 | **C4** | `C4_03_BC_Pi_CondNormal.v` | `C4_01_PerturbedRadixOrbit`, `C3_BBPIdentity` | 传递消费 `C3_BBPIdentity` | 200 | `V-C4-2`：实例化 `pro_bbp_pi`（$b=16, r_n=P(n)$，目标 $\pi/16$）、证 $P(n)$ 精确有理分式与锐尾界 $T_n \le 1/(15(n+1)^2) < 1/(4(n+1))$、借 `{16^{n+1}(\pi/16)} = {16^n \pi}` 与一步左移导出 `bc_pi_conditional_normality` |
| 24 | **C4** | `C4_04_Obstruction_Stoneham_vs_BBP.v` | `C4_01..03`, `Stoneham_02_PrimRootMod3Pow`, `Stoneham_05_PerturbedOrbitBridge` | 仅 `Stdlib` | 230 | `V-C4-3`：两层障碍分离——Layer 1 未放大尾质量 `UnamplifiedTailMassSpec`（O2-a 调和倍增发散证伪 BBP($\ln 2$)）；Layer 2 广义近似零窗大阶原根规格 `ApproxZeroWindowPrimRootSpec`（含正阶/真阶最小性/原根密度/块正密度/任意 $\theta>0$ 放大容忍 + O1-bridge 周期跟踪定理）与 O3（必须消费 O2-a/O2-b 动力学放大爆破 $b^{L-1}r_M>\theta$ 构造性证伪 `-> Empty_set`） |

### 1.3 全项目规模汇总表

| 构件 | 独立叶数 | 预估行数（中值） | 预估行数区间 | 对现有 `S01..S15` 依赖状况 | 核心可执行提取出口 |
|---|---:|---:|---|---|---|
| **C0 共享脊柱** | 4 | 860 | 750–970 | **0 依赖**（纯 `Stdlib`） | `digit_at`, `word_at`, `shadow_modulus_N0` |
| **C1 左翼（无理测度 $\to$ 三联界）** | 5 | 1,040 | 960–1,120 | 仅 `C1_05` 只读消费 `UpReqSqrt3Irrational`/`piu_zz_constants` 及隔离证明桥 `piu_mu_criterion`（`C1_01..04` **0 依赖**） | `c1_find_diff_digit_N`, `c1_next_diff_digit_N`, `c1_next_period_break_N`, `c1_pi_hex_carry_fuel_*` |
| **C2 右翼 R1（Stoneham $\alpha_{2,3}$）** | 5 | 1,480 | 1,380–1,580 | **0 依赖**（纯 `Stdlib` + C0 + C4_01） | `stoneham_K0`, `stoneham_N0`, `stoneham_perturbed_orbit` |
| **C3 右翼 R2（纯 $\mathbb{Q}[i]$ BBP + 抽取器）** | 6 | 1,830 | 1,700–1,960 | 证明层只读消费 `S01..S11`/`LW3`/`mach_fold_*`；**运行时核 `C3_BBPExtractorN` 0 依赖** | `bbp_pi_hex_digit_N`, `bbp_pi_hex_window_N`, `bbp_pi_self_check` |
| **C4 右翼 R3+R4（Bailey–Crandall + 障碍）** | 4 | 780 | 720–840 | 仅 `C4_02` 消费 `UpReqLn2Irrational`、`C4_03` 消费 `C3_BBPIdentity` | `pro_orbit_exec`, `bc_ln2_conditional_normality`, `bc_pi_conditional_normality` |
| **总计** | **24 叶** | **~5,990 行** | **5,510–6,470 行** | **现有 742 件基座 0 改动** | **全线 `gate6` 0/0/0 + `gate7` `Obj.magic` 0/0** |

---

## §2 核心 `Set` 载体类型与主定理逐字规格（Rocq 9.3.0）

> **统一编译约定**：全部签名采用纯 ASCII 命名、顶层导出（不包 `Module ... End`，规避 `gate7` 模块域排除）、零 `Prop` 字段、零依赖布尔 `sigT` 大消除、零抽象类型参数 `A : Set`（根除 E1/E2/E3），全部计算内核与组合子均以 `Defined.` 结尾。

### 2.1 C0 共享脊柱（`C0_SetOrderQ` / `C0_DigitStream` / `C0_EquidistNormal` / `C0_Shadowing`）

- **绕开 LPO**：`NonBadicWitness b x` 显式提供 `nbw_gap : N -> Q` 隔离 $\{b^n x\}$ 与整数边界，经纯乘法 $O(1)$ 位宽函数 `nbw_prec b n delta := n * N.size b + Pos.size (Qden delta) + 2` 保证 $b^n \cdot 2^{-k} < \delta/4$，一步 `Qfloor` 确定 `scaled_floor`（零无界搜索）。
- **零 `Obj.magic`**：全线使用无参单态 `Inductive BoolEq (x : bool) : bool -> Set := booleq_refl : BoolEq x x.`；全部 Record 单态化锁定于 `N`/`Z`/`Q`/`positive`；二选一分支仅用 `sum` 或布尔计算分支。
- **防一元 `nat` 爆炸**：位宽/进制/步数/计数全为二进制 `N`/`Z`/`positive`；`qpow2_neg k := 1 # Pos.shiftl 1%positive k` 免 `Qred`；`count_lt` 规范面按 `N.peano_rect`，计算面配尾递归 `count_lt_acc` 并证等价。

```coq
(* === C0_SetOrderQ.v: 全项目唯一纯 Set 无 Prop 载荷底座 === *)
Inductive BoolEq (x : bool) : bool -> Set :=
| booleq_refl : BoolEq x x.

Definition QleS   (x y : Q)   : Set := BoolEq (Qle_bool x y) true.
Definition QltS   (x y : Q)   : Set := BoolEq (negb (Qle_bool y x)) true.
Definition QeqS   (x y : Q)   : Set := BoolEq (Qeq_bool x y) true.
Definition ZleS   (x y : Z)   : Set := BoolEq (Z.leb x y) true.
Definition ZltS   (x y : Z)   : Set := BoolEq (Z.ltb x y) true.
Definition ZeqS   (x y : Z)   : Set := BoolEq (Z.eqb x y) true.
Definition ZneS   (x y : Z)   : Set := BoolEq (negb (Z.eqb x y)) true.
Definition NleS   (x y : N)   : Set := BoolEq (N.leb x y) true.
Definition NltS   (x y : N)   : Set := BoolEq (N.ltb x y) true.
Definition NeqS   (x y : N)   : Set := BoolEq (N.eqb x y) true.
Definition NatLeS (x y : nat) : Set := BoolEq (Nat.leb x y) true.

Definition qpow2_neg (k : N) : Q := Qmake 1 (Pos.shiftl 1%positive k).
Definition Qpow_N (q : Q) (n : N) : Q := Qpower q (Z.of_N n).
Definition Qfrac (q : Q) : Q := q - inject_Z (Qfloor q).
Definition Qdist_torus (u v : Q) : Q := let d := Qabs (u - v) in Qmin d (1 - d).

Definition Qceil_ratio_N (M : N) (eps : Q) : N :=
  Z.to_N ((4 * Z.of_N M * Z.pos (Qden eps) + Qnum eps - 1) / Qnum eps)%Z.

Record QReal : Set := mkQReal {
  qr_approx : N -> Q;
  qr_cauchy : forall k m : N, NleS k m ->
    QleS (Qabs (qr_approx k - qr_approx m)) (qpow2_neg k)
}.

Definition QReal_eq (x y : QReal) : Set :=
  forall k : N, QleS (Qabs (qr_approx x k - qr_approx y k)) ((2 # 1) * qpow2_neg k).

(* === C0_DigitStream.v: V-C0-1 非 b-adic 见证与无符号确定性数字流 === *)
Record NonBadicWitness (b : N) (x : QReal) : Set := mkNonBadicWitness {
  nbw_base_ge2 : NleS 2 b;
  nbw_gap      : N -> Q;
  nbw_gap_pos  : forall n : N, QltS 0 (nbw_gap n);
  nbw_sep      : forall (n : N) (m : Z) (k : N),
    QleS (nbw_gap n)
         (Qabs (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k - inject_Z m)
          + Qpow_N (inject_Z (Z.of_N b)) n * qpow2_neg k)
}.

Definition nbw_prec (b n : N) (delta : Q) : N :=
  (n * N.size b + Pos.size (Qden delta) + 2)%N.

Theorem nbw_prec_bound :
  forall (b n : N) (delta : Q), NleS 2 b -> QltS 0 delta ->
    QltS (Qpow_N (inject_Z (Z.of_N b)) n * qpow2_neg (nbw_prec b n delta))
         ((1 # 4) * delta).

Definition scaled_floor (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N) : Z :=
  Qfloor (Qpow_N (inject_Z (Z.of_N b)) n
          * qr_approx x (nbw_prec b n (nbw_gap b x W n))).

Definition digit_at (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N) : N :=
  Z.to_N (scaled_floor b x W (N.succ n) - Z.of_N b * scaled_floor b x W n)%Z.

Definition DigitStream (b : N) (x : QReal) (W : NonBadicWitness b x) : N -> N :=
  digit_at b x W.

Definition word_at (b : N) (x : QReal) (W : NonBadicWitness b x) (n L : N) : N :=
  Z.to_N (scaled_floor b x W (n + L)
          - Z.of_N (N.pow b L) * scaled_floor b x W n)%Z.

Theorem scaled_floor_stable :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n k : N),
    NleS (nbw_prec b n (nbw_gap b x W n)) k ->
    ZeqS (Qfloor (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k))
         (scaled_floor b x W n).

Theorem digit_at_range :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n : N),
    NltS (digit_at b x W n) b.

Theorem digit_stream_interval_invariant :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n k : N),
    NleS (nbw_prec b n (nbw_gap b x W n)) k ->
    prod
      (QltS (inject_Z (scaled_floor b x W n) / Qpow_N (inject_Z (Z.of_N b)) n)
            (qr_approx x k))
      (QltS (qr_approx x k)
            (inject_Z (scaled_floor b x W n + 1) / Qpow_N (inject_Z (Z.of_N b)) n)).

Theorem digit_stream_unique :
  forall (b : N) (x y : QReal)
         (Wx : NonBadicWitness b x) (Wy : NonBadicWitness b y),
    QReal_eq x y ->
    forall n : N, NeqS (digit_at b x Wx n) (digit_at b y Wy n).

Theorem word_at_iff_orbit_interval :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (n L w k : N),
    NleS 1 L -> NltS w (N.pow b L) ->
    NleS (N.max (nbw_prec b n (nbw_gap b x W n))
                (nbw_prec b (n + L) (nbw_gap b x W (n + L)))) k ->
    let fn := (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k
               - inject_Z (scaled_floor b x W n))%Q in
    let lo := (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) L)%Q in
    let hi := (inject_Z (Z.of_N (N.succ w)) / Qpow_N (inject_Z (Z.of_N b)) L)%Q in
    BoolEq (N.eqb (word_at b x W n L) w)
           (andb (Qle_bool lo fn) (negb (Qle_bool hi fn))).

(* C1 无理测度自动适配器（二进制 q : positive，兼容 E=sigma 与 E=sigma+tau） *)
Record IrratMeasureWitness (x : QReal) : Set := mkIrratMeasureWitness {
  imw_alpha   : N;
  imw_tau     : N;
  imw_tau_pos : NleS 1 imw_tau;
  imw_c0      : Q;
  imw_c0_pos  : QltS 0 imw_c0;
  imw_bound   : forall (q : positive) (p : Z) (k : N),
    QleS (Qpow_N imw_c0 imw_tau)
         (Qpow_N (Qabs (inject_Z (Z.pos q) * qr_approx x k - inject_Z p)
                  + inject_Z (Z.pos q) * qpow2_neg k) imw_tau
          * Qpow_N (inject_Z (Z.pos q)) imw_alpha)
}.

Definition irrat_measure_to_nonbadic
  (b : N) (Hb : NleS 2 b) (x : QReal) (IM : IrratMeasureWitness x)
  : NonBadicWitness b x. (* Defined. 内部 E := (imw_alpha + imw_tau - 1) / imw_tau, gap n := c0 / b^(E*n) *)

(* === C0_EquidistNormal.v: V-C0-2 一致星偏差模量与正规性模量 === *)
Record QOrbitOk (u : N -> Q) : Set := mkQOrbitOk {
  qo_ge0 : forall n : N, QleS 0 (u n);
  qo_lt1 : forall n : N, QltS (u n) 1
}.

Definition count_lt (u : N -> Q) (N0 : N) (t : Q) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun k acc => if negb (Qle_bool t (u k)) then N.succ acc else acc) N0.

Definition count_word (b : N) (x : QReal) (W : NonBadicWitness b x)
                      (N0 L w : N) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun k acc => if N.eqb (word_at b x W k L) w then N.succ acc else acc) N0.

Record EquidistModulus (u : N -> Q) : Set := mkEquidistModulus {
  em_mod     : Q -> N;
  em_mod_pos : forall eps : Q, QltS 0 eps -> NleS 1 (em_mod eps);
  em_disc    : forall (eps : Q), QltS 0 eps ->
    forall (N0 : N), NleS (em_mod eps) N0 ->
    forall (t : Q), QleS 0 t -> QleS t 1 ->
      QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)) eps
}.

Record NormalModulus (b : N) (x : QReal) (W : NonBadicWitness b x) : Set := mkNormalModulus {
  nm_mod     : N -> Q -> N;
  nm_mod_pos : forall (L : N) (eps : Q), NleS 1 L -> QltS 0 eps -> NleS 1 (nm_mod L eps);
  nm_freq    : forall (L : N) (eps : Q), NleS 1 L -> QltS 0 eps ->
    forall (N0 : N), NleS (nm_mod L eps) N0 ->
    forall (w : N), NltS w (N.pow b L) ->
      QleS (Qabs (inject_Z (Z.of_N (count_word b x W N0 L w)) / inject_Z (Z.of_N N0)
                  - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)) eps
}.

Theorem grid_to_star_disc :
  forall (u : N -> Q) (N0 M : N) (eps1 : Q),
    QOrbitOk u -> NleS 1 N0 -> NleS 1 M -> QleS 0 eps1 ->
    (forall j : N, NleS j M ->
      let tj := (inject_Z (Z.of_N j) / inject_Z (Z.of_N M))%Q in
      QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 tj)) / inject_Z (Z.of_N N0) - tj)) eps1) ->
    forall t : Q, QleS 0 t -> QleS t 1 ->
      QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t))
           (eps1 + (1 # 1) / inject_Z (Z.of_N M)).

Theorem star_disc_to_interval :
  forall (u : N -> Q) (E : EquidistModulus u) (eps : Q),
    QltS 0 eps ->
    forall (N0 : N), NleS (em_mod u E ((1 # 2) * eps)) N0 ->
    forall (a c : Q), QleS 0 a -> QleS a c -> QleS c 1 ->
      QleS (Qabs ((inject_Z (Z.of_N (count_lt u N0 c)) - inject_Z (Z.of_N (count_lt u N0 a)))
                  / inject_Z (Z.of_N N0) - (c - a))) eps.

Definition normal_to_proxy_equidist
  (b : N) (x : QReal) (W : NonBadicWitness b x) (NM : NormalModulus b x W)
  (u : N -> Q) (Hu : QOrbitOk u)
  (Htrack : forall (n L : N), NleS 1 L ->
    BoolEq (andb (Qle_bool (inject_Z (Z.of_N (word_at b x W n L)) / Qpow_N (inject_Z (Z.of_N b)) L) (u n))
                 (negb (Qle_bool (inject_Z (Z.of_N (N.succ (word_at b x W n L))) / Qpow_N (inject_Z (Z.of_N b)) L) (u n))))
           true)
  : EquidistModulus u. (* Defined. 取 L := Pos.size (Qden ((1#3)*eps)), 调 nm_mod L (eps / (3 * b^L)) *)

(* === C0_Shadowing.v: V-C0-3 定量环面 shadowing 主脊柱 === *)
Record ShadowingModulus (x y : N -> Q) : Set := mkShadowingModulus {
  sm_cut   : Q -> N;
  sm_bound : forall (delta : Q), QltS 0 delta ->
    forall (n : N), NleS (sm_cut delta) n ->
      QleS (Qdist_torus (x n) (y n)) delta
}.

Definition linear_to_torus_shadowing
  (x y : N -> Q) (cut : Q -> N)
  (Hlin : forall (delta : Q), QltS 0 delta ->
    forall (n : N), NleS (cut delta) n -> QleS (Qabs (x n - y n)) delta)
  : ShadowingModulus x y. (* Defined. *)

Definition shadow_modulus_N0 (em_x : Q -> N) (sm_xy : Q -> N) (eps : Q) : N :=
  if Qle_bool 1 eps then 1%N
  else N.max 1%N (N.max (em_x ((1 # 8) * eps))
                        (Qceil_ratio_N (sm_xy ((1 # 4) * eps)) eps)).

Theorem shadowing_preserves_equidist :
  forall (x y : N -> Q),
    QOrbitOk x -> QOrbitOk y ->
    EquidistModulus x -> ShadowingModulus x y ->
    EquidistModulus y. (* Defined. em_mod := shadow_modulus_N0 (em_mod x Ex) (sm_cut x y Sxy) *)

Theorem shadowed_orbit_implies_normal :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (y : N -> Q),
    QOrbitOk y -> EquidistModulus y ->
    (forall (delta : Q), QltS 0 delta ->
      sigT (fun M : N => forall (n k : N), NleS M n ->
        NleS (nbw_prec b n (nbw_gap b x W n)) k ->
        QleS (Qdist_torus (y n)
                (Qpow_N (inject_Z (Z.of_N b)) n * qr_approx x k
                 - inject_Z (scaled_floor b x W n)))
             (delta + Qpow_N (inject_Z (Z.of_N b)) n * qpow2_neg k))) ->
    NormalModulus b x W. (* Defined. *)
```

---

### 2.2 C1 左翼：无理测度 $\to$ 显式游程、周期块界与可提取见证（`C1_01..05`）

- **绕开 LPO**：有限前缀和区间包围 + `Q` 稠密性构造桥（`Qlt_le_dec`）无需实数无穷级数；`c1_next_diff_digit_N` 在确定有限窗口 $[N+1, N+L_{\max}+1]$ 内经 `positive` 结构二分扫描必停机并吐出显式差异位 $k$。
- **零 `Obj.magic` 与零 `Prop` 语句面**：统一复用 `C0_SetOrderQ` 单态 `BoolEq` 序谓词；`C1_01..04` **零导入 `piu_mu_criterion`**，历史 `piu_mu_MuBound` 消费仅隔离于 `C1_05_Instances_Sqrt3_Pi.v` 的专用非运行证明桥（语句面全部使用纯 `Set` `NatLeS`/`QltS`/`QleS`，彻底清除裸 `Prop` `(1 <= q)%nat`）；`c1_next_diff_digit_N` 与 `c1_next_period_break_N` 仅用 `sigT` 携纯 `N` 见证 + 单态 `BoolEq` 积，`None` 分支由内部矛盾调 `False_rect`（零 `Obj.magic`）。
- **防一元 `nat` 爆炸**：`b, E, tau, M_num, M_den, N, L, s, p, W` 及全部可提取入口（`c1_find_diff_digit_N`, `c1_next_diff_digit_N`, `c1_next_period_break_N`）全用二进制 `Z`/`N`（彻底撤除无界 `N.to_nat` 逃逸接口）；证明走 `Z.pow_le_mono_r_iff` 指数约简；扫描器 `c1_scan_diff_pos` 按 `positive` 二分递归，栈深 $O(\log L_{\max})$ 且短路；`C1_05` 中 `c1_from_piu_mu_criterion` 仅作符号证明桥，绝不在运行时或 `vm_compute` 对大 `q` 调用 `Z.to_nat`。

```coq
(* === C1_01_SetOrderCore.v（复用 C0_SetOrderQ 之 BoolEq/ZleS/ZltS/ZneS/NleS/NatLeS/QleS/QltS） === *)
Definition c1_log2_cap_Z (b M_num M_den : Z) : N :=
  let qM := Z.div (M_num + M_den - 1)%Z M_den in
  Z.to_N (Z.div (Z.log2 qM + Z.log2 b)%Z (Z.log2 b)).

Theorem c1_log2_cap_sound :
  forall b M_num M_den : Z,
    ZleS 2 b -> ZleS 1 M_num -> ZleS 1 M_den ->
    ZltS M_num (M_den * Z.pow b (Z.of_N (c1_log2_cap_Z b M_num M_den)))%Z.

(* === C1_02_BaseBExpansion.v === *)
Record C1_BaseBStream : Set := mkC1BaseBStream {
  c1_base     : Z;
  c1_base_ge2 : ZleS 2 c1_base;
  c1_d0       : Z;
  c1_digit    : N -> Z;
  c1_digit_lo : forall k : N, ZleS 0 (c1_digit k);
  c1_digit_hi : forall k : N, ZltS (c1_digit k) c1_base;
  c1_x_seq    : N -> Q;
  c1_enclose  : forall (N_pos : N) (eps : Q),
    QltS 0 eps ->
    sigT (fun K : N => forall m : N, NleS K m ->
      prod (QleS (inject_Z (c1_prefix_num c1_base c1_d0 c1_digit N_pos)
                  / inject_Z (Z.pow c1_base (Z.of_N N_pos)) - eps) (c1_x_seq m))
           (QleS (c1_x_seq m)
                 (inject_Z (c1_prefix_num c1_base c1_d0 c1_digit N_pos + 1)%Z
                  / inject_Z (Z.pow c1_base (Z.of_N N_pos)) + eps)))
}.

Definition c1_stream_from_c0
  (b : N) (x : QReal) (W : NonBadicWitness b x) : C1_BaseBStream. (* Defined. *)

Definition c1_periodic_num (S : C1_BaseBStream) (s p : N) : Z :=
  let b := c1_base S in
  let Ps := c1_prefix_num b (c1_d0 S) (c1_digit S) s in
  let Bval := c1_block_val b (c1_digit S) s p in
  (Ps * (Z.pow b (Z.of_N p) - 1) + Bval)%Z.

Definition c1_periodic_den (S : C1_BaseBStream) (s p : N) : Z :=
  (Z.pow (c1_base S) (Z.of_N s) * (Z.pow (c1_base S) (Z.of_N p) - 1))%Z.

Theorem c1_periodic_telescoping_bound :
  forall (S : C1_BaseBStream) (s p W : N),
    NleS 1%N p -> NleS p W ->
    (forall j : N, NleS 1%N j -> NleS j (W - p)%N ->
       ZeqS (c1_digit S (s + j + p)%N) (c1_digit S (s + j)%N)) ->
    forall (d_val : Q),
      (forall eps : Q, QltS 0 eps ->
         sigT (fun K : N => forall m : N, NleS K m ->
           QleS d_val (Qabs (inject_Z (c1_periodic_den S s p) * c1_x_seq S m
                             - inject_Z (c1_periodic_num S s p)) + eps))) ->
      QleS d_val (inject_Z (Z.pow (c1_base S) (Z.of_N p) - 1)%Z
                  / inject_Z (Z.pow (c1_base S) (Z.of_N W))).

(* === C1_03_DiophantineRunBounds.v === *)
Record C1_DiophantinePowerBound (x_seq : N -> Q) : Set := mkC1DPB {
  c1_E       : N; (* |q*x - p|^tau * q^E >= (M_den/M_num)^tau, mu = 1 + E/tau *)
  c1_tau     : N;
  c1_tau_ge1 : NleS 1%N c1_tau;
  c1_M_num   : Z; (* M_num / M_den = 2*kappa = 1/c0 *)
  c1_M_den   : Z;
  c1_Mnum_p  : ZleS 1 c1_M_num;
  c1_Mden_p  : ZleS 1 c1_M_den;
  c1_dval    : Z -> Z -> Q;
  c1_dval_nn : forall p q : Z, ZleS 1 q -> QleS 0 (c1_dval p q);
  c1_dval_le : forall (p q : Z), ZleS 1 q ->
    sigT (fun K : N => forall m : N, NleS K m ->
      QleS (c1_dval p q) (Qabs (inject_Z q * x_seq m - inject_Z p)));
  c1_pow_lb  : forall (p q : Z), ZleS 1 q ->
    QleS (inject_Z (Z.pow c1_M_den (Z.of_N c1_tau)))
      (inject_Z (Z.pow c1_M_num (Z.of_N c1_tau))
       * Qpower (c1_dval p q) (Z.of_N c1_tau)
       * inject_Z (Z.pow q (Z.of_N c1_E)))
}.

(* V-C1-2 主定理 A & B：双侧 0/(b-1)-游程精确整幂界与线性界（C1_03 全叶零 piu_mu_* / 零 Prop 依赖） *)
Theorem c1_twosided_run_exact_pow :
  forall (S : C1_BaseBStream) (B : C1_DiophantinePowerBound (c1_x_seq S))
         (N_pos L : N) (edge : bool),
    (forall j : N, NleS 1%N j -> NleS j L ->
       ZeqS (c1_digit S (N_pos + j)%N) (if edge then (c1_base S - 1)%Z else 0%Z)) ->
    ZleS (Z.pow (c1_M_den B) (Z.of_N (c1_tau B))
          * Z.pow (c1_base S) (Z.of_N (c1_tau B * L)%N))%Z
         (Z.pow (c1_M_num B) (Z.of_N (c1_tau B))
          * Z.pow (c1_base S) (Z.of_N (c1_E B * N_pos)%N))%Z.

Theorem c1_twosided_run_linear_bound :
  forall (S : C1_BaseBStream) (B : C1_DiophantinePowerBound (c1_x_seq S))
         (Cb N_pos L : N) (edge : bool),
    ZleS (c1_M_num B) (c1_M_den B * Z.pow (c1_base S) (Z.of_N Cb))%Z ->
    (forall j : N, NleS 1%N j -> NleS j L ->
       ZeqS (c1_digit S (N_pos + j)%N) (if edge then (c1_base S - 1)%Z else 0%Z)) ->
    NleS L (N.div (c1_E B * N_pos)%N (c1_tau B) + Cb)%N.

(* V-C1-3 主定理：周期块精确整幂界与临界指数线性界 *)
Theorem c1_periodic_block_exact_pow :
  forall (S : C1_BaseBStream) (B : C1_DiophantinePowerBound (c1_x_seq S))
         (s p W : N),
    NleS 1%N p -> NleS p W ->
    (forall j : N, NleS 1%N j -> NleS j (W - p)%N ->
       ZeqS (c1_digit S (s + j + p)%N) (c1_digit S (s + j)%N)) ->
    ZleS (Z.pow (c1_M_den B) (Z.of_N (c1_tau B))
          * Z.pow (c1_base S) (Z.of_N (c1_tau B * W)%N))%Z
         (Z.pow (c1_M_num B) (Z.of_N (c1_tau B))
          * Z.pow (c1_base S) (Z.of_N (c1_E B * s)%N)
          * Z.pow (Z.pow (c1_base S) (Z.of_N p) - 1)%Z
                  (Z.of_N (c1_E B + c1_tau B)%N))%Z.

Theorem c1_periodic_block_linear_bound :
  forall (S : C1_BaseBStream) (B : C1_DiophantinePowerBound (c1_x_seq S))
         (Cb s p W : N),
    ZleS (c1_M_num B) (c1_M_den B * Z.pow (c1_base S) (Z.of_N Cb))%Z ->
    NleS 1%N p -> NleS p W ->
    (forall j : N, NleS 1%N j -> NleS j (W - p)%N ->
       ZeqS (c1_digit S (s + j + p)%N) (c1_digit S (s + j)%N)) ->
    NleS W (N.div (c1_E B * s + (c1_E B + c1_tau B) * p + c1_tau B * Cb - 1)%N
                  (c1_tau B)).

(* === C1_04_ExtractableWitness.v: 零 Obj.magic 纯二进制 N 见证（彻底封死一元 nat 逃逸） === *)
Definition c1_run_cap_N (E tau Cb N_pos : N) : N :=
  (N.div (E * N_pos)%N tau + Cb)%N.

(* 纯运行时二进制扫描核（解耦证明记录 B，绝不触发任何 c1_pow_lb / Z.to_nat 求值） *)
Definition c1_find_diff_digit_N
  (digit : N -> Z) (base E tau Cb N_pos : N) (edge : bool) : N. (* Defined. 调 c1_scan_diff_pos *)

Definition c1_next_diff_digit_N
  (S : C1_BaseBStream) (B : C1_DiophantinePowerBound (c1_x_seq S))
  (Cb : N) (HCb : ZleS (c1_M_num B) (c1_M_den B * Z.pow (c1_base S) (Z.of_N Cb))%Z)
  (N_pos : N) (edge : bool)
  : sigT (fun k : N =>
      prod (NleS 1%N k)
           (prod (NleS k (c1_run_cap_N (c1_E B) (c1_tau B) Cb N_pos + 1)%N)
                 (ZneS (c1_digit S (N_pos + k)%N)
                       (if edge then (c1_base S - 1)%Z else 0%Z)))). (* Defined. *)

Definition c1_next_period_break_N
  (S : C1_BaseBStream) (B : C1_DiophantinePowerBound (c1_x_seq S))
  (Cb : N) (HCb : ZleS (c1_M_num B) (c1_M_den B * Z.pow (c1_base S) (Z.of_N Cb))%Z)
  (s p : N) (Hp : NleS 1%N p)
  : sigT (fun k : N =>
      prod (NleS (N.succ p) k)
           (prod (NleS k (N.div (c1_E B * s + (c1_E B + c1_tau B) * p + c1_tau B * Cb - 1)%N (c1_tau B) + 1)%N)
                 (ZneS (c1_digit S (s + k)%N)
                       (c1_digit S (s + k - p)%N)))). (* Defined. *)

(* 仅供极小下标兼容调用的受限 nat 推论（严禁进入大 N 提取/运行路径，见 §4.3 清单） *)
Definition c1_next_diff_digit_nat_small
  (S : C1_BaseBStream) (B : C1_DiophantinePowerBound (c1_x_seq S))
  (Cb : N) (HCb : ZleS (c1_M_num B) (c1_M_den B * Z.pow (c1_base S) (Z.of_N Cb))%Z)
  (N_pos : nat) (Hsmall : NatLeS N_pos 1000) (edge : bool)
  : sigT (fun k : nat =>
      prod (NatLeS 1 k)
           (ZneS (c1_digit S (N.of_nat (N_pos + k)))
                 (if edge then (c1_base S - 1)%Z else 0%Z))). (* Defined. *)

(* === C1_03 / C1_05: 严格盈余进位保护分离定理与历史 piu_mu_criterion 隔离证明桥 === *)
Theorem c1_carry_guard_sep :
  forall (S : C1_BaseBStream) (B : C1_DiophantinePowerBound (c1_x_seq S))
         (Cb N_pos : N) (p_int : Z),
    ZleS (c1_M_num B) (c1_M_den B * Z.pow (c1_base S) (Z.of_N Cb))%Z ->
    QleS ((1 # 1) / inject_Z (Z.pow (c1_base S)
            (Z.of_N (c1_run_cap_N (c1_E B) (c1_tau B) Cb N_pos + 1)%N)))
         (c1_dval B p_int (Z.pow (c1_base S) (Z.of_N N_pos))).

(* 严格正余量下界（直接对接 C3 严格 real_lt 守卫，彻底绕开 S02.real_le 构造性强析取！） *)
Theorem c1_carry_guard_sep_strict :
  forall (B : C1_DiophantinePowerBound bbp_pi_xseq) (M_max : N -> N) (n : N) (p_int : Z),
    ZltS (Z.pow (c1_M_num B * Z.of_N (32 * (4 * n + 4 * M_max n + 5))%N)%Z (Z.of_N (c1_tau B)))
         (Z.pow (c1_M_den B) (Z.of_N (c1_tau B))
          * Z.pow 16%Z (Z.of_N (c1_tau B * M_max n - c1_E B * (n + 1))%N))%Z ->
    NleS (c1_E B * (n + 1))%N (c1_tau B * M_max n)%N ->
    QltS (inject_Z (Z.of_N (32 * (4 * n + 4 * M_max n + 5))%N))
         (Qpow_N (16 # 1) (M_max n) * c1_dval B p_int (Z.pow 16%Z (Z.of_N (n + 1)%N))).

(* C1_05: 与 C3 PiNon16AdicGuard 100% 对齐的三档严格盈余燃料（均含线性误差因子 32*(4n+4M+5) 余量） *)
Definition c1_pi_hex_carry_fuel_zz71032 (N_pos : N) : N := (7 * (N_pos + 1) + 9)%N.  (* ZZ2020 E/tau=6.103206, min margin +0.5960 *)
Definition c1_pi_hex_carry_fuel_zz8     (N_pos : N) : N := (8 * (N_pos + 1) + 9)%N.  (* mu=8 / raw piu_mu ZZ2020, min margin +0.6789 / +0.5757 *)
Definition c1_pi_hex_carry_fuel_hcage   (N_pos : N) : N := (10 * (N_pos + 1) + 9)%N. (* planb1_hcage E/tau=9.5, min margin +0.1414 *)

(* C1_05 专用历史证明桥（绝不进入 OCaml 运行路径；语句面全为纯 Set 零裸 Prop！） *)
Definition c1_from_piu_mu_criterion
  (sigma tau : nat) (dval : Z -> Z -> Q) (kappa : Q) (x_seq : N -> Q)
  (Htau : NatLeS 1 tau) (Hkap : QltS 0 kappa)
  (Hp   : forall a b : Z, QleS 0 (dval a b))
  (Hmb  : piu_mu_MuBound sigma tau dval kappa (1 # 2))
  (Hmir : forall (p : Z) (q : nat), NatLeS 1 q ->
            sigT (fun K : N => forall m : N, NleS K m ->
              QleS (dval (Z.of_nat q) (- p))
                   (Qabs (inject_Z (Z.of_nat q) * x_seq m - inject_Z p))))
  : C1_DiophantinePowerBound x_seq. (* 仅用于符号证明桥，c1_pow_lb 内部按 Z.to_nat q 适配，绝不在运行时或 vm_compute 对大 q 求值 *)
```

---

### 2.3 C2 右翼 R1：Stoneham 数 $\alpha_{2,3}$ 无条件定量正规性（`Stoneham_01..05`）

- **绕开 LPO**：$P_K \equiv 1 \pmod 3$ 与几何尾项 $< 2/(3^{K+1} 2^{3^{K+1}})$ 推出全部 $m \in [3^K, 3^{K+1}-1]$ 精确零进位 `stoneham_floor_exact`，初等反三角不等式直接构造 `NonBadicWitness 2%N`（无需无理测度）。
- **零 `Obj.magic`**：经总师裁决 H1，将 C2 草稿 `QleT`/`ZleT`/`AndT` 统一升级为 `C0_SetOrderQ` 零 Prop 载荷的 `QleS`/`QltS`/`QeqS`/`ZleS`/`ZltS`/`ZeqS`/`prod`；无依赖布尔大消除、无抽象类型参数。
- **防一元 `nat` 爆炸与 $2^L$ 组合爆炸**：位序/长度/周期/门槛全为 `Z`/`positive`（仅级数阶 $K$ 用浅层 `nat`）；$\mathbb{E}_{\mathrm{unif}}[(A_M f)^2] \le w/(2M)$ 按纯符号二进位 Fubini 归纳证明（绝不展开 $2^L$ 项求和）；双轨闭式 `stoneham_K0` 以 $O(\log(w/\varepsilon))$ 计算指数阶，`stoneham_N0 := Z.pow 3 (stoneham_K0 w eps)` 二进制快速幂计算；部分和以通分范式 $P_K / (3^K 2^{3^K})$ 规避 `QArith` 分母膨胀。

```coq
(* === Stoneham_01_DefAndNonBadic.v（复用 C0_SetOrderQ 载体） === *)
Definition stoneham_term (k : nat) : Q :=
  match k with
  | O => 0 # 1
  | S k' => 1 # (Pos.pow 3 (Pos.of_nat (S k')) * Pos.pow 2 (Pos.pow 3 (Pos.of_nat (S k'))))
  end.

Fixpoint stoneham_P (K : nat) : Z :=
  match K with
  | O => 0%Z
  | S O => 1%Z
  | S K' => (3 * Z.pow 2 (2 * Z.pow 3 (Z.of_nat K')) * stoneham_P K' + 1)%Z
  end.

(* 范式部分和：P_K / (3^K * 2^(3^K))，与逐项累加 stoneham_partial 等价，杜绝 Qplus 分母膨胀 *)
Definition stoneham_partial_norm (K : nat) : Q :=
  match K with
  | O => 0 # 1
  | S _ => stoneham_P K # (Pos.pow 3 (Pos.of_nat K) * Pos.pow 2 (Pos.pow 3 (Pos.of_nat K)))
  end.

Theorem stoneham_P_mod3 : forall K : nat,
  ZleS 1 (Z.of_nat K) -> ZeqS (Z.modulo (stoneham_P K) 3) 1%Z.

Theorem stoneham_tail_bounds : forall K M : nat,
  ZleS (Z.of_nat (S K)) (Z.of_nat M) ->
  prod
    (QleS (stoneham_term (S K)) (stoneham_partial_norm M - stoneham_partial_norm K))
    (QltS (stoneham_partial_norm M - stoneham_partial_norm K) ((2 # 1) * stoneham_term (S K))).

Theorem stoneham_floor_exact : forall (K : nat) (m : Z) (M : nat),
  ZleS 1 (Z.of_nat K) ->
  ZleS (Z.pow 3 (Z.of_nat K)) m ->
  ZltS m (Z.pow 3 (Z.of_nat (S K))) ->
  ZleS (Z.of_nat (S K)) (Z.of_nat M) ->
  ZeqS (Qfloor (inject_Z (Z.pow 2 m) * stoneham_partial_norm M))
       (Qfloor (inject_Z (Z.pow 2 m) * stoneham_partial_norm K)).

Definition stoneham_qreal : QReal. (* Defined. *)
Definition stoneham_non_badic_2 : NonBadicWitness 2%N stoneham_qreal. (* Defined. *)

(* === Stoneham_02_PrimRootMod3Pow.v === *)
Theorem pow2_lift_mod3 : forall k : nat,
  ZleS 1 (Z.of_nat k) ->
  sigT (fun q : Z =>
    prod (ZeqS (Z.pow 2 (2 * Z.pow 3 (Z.of_nat (k - 1)))) (1 + q * Z.pow 3 (Z.of_nat k))%Z)
         (ZeqS (Z.modulo q 3) 1%Z)).

Theorem ord_pow3_2 : forall (k : nat) (d : Z),
  ZleS 1 (Z.of_nat k) -> ZleS 1 d ->
  ZeqS (Z.modulo (Z.pow 2 d) (Z.pow 3 (Z.of_nat k))) 1%Z ->
  ZeqS (Z.modulo d (2 * Z.pow 3 (Z.of_nat (k - 1)))) 0%Z.

Theorem single_period_word_count_err :
  forall (k : nat) (w : positive) (a u : Z),
    ZleS 1 (Z.of_nat k) -> ZeqS (Z.gcd a 3) 1%Z ->
    ZleS 0 u -> ZltS u (Z.pow 2 (Z.pos w)) ->
    ZleS (Z.abs (3 * Z.pow 2 (Z.pos w) * period_word_count k w a u
                 - 2 * Z.pow 3 (Z.of_nat k)))
         (4 * Z.pow 2 (Z.pos w)).

(* === Stoneham_03_QuantHotSpotL2.v === *)
Theorem cesaro_L2_unif_bound :
  forall (w M : positive) (u : Z),
    ZleS 0 u -> ZltS u (Z.pow 2 (Z.pos w)) ->
    QleS (unif_cesaro_L2 w M u) (Z.pos w # (2 * M)).

Theorem quantitative_hotspot_normal :
  forall (bit_oracle : Z -> bool) (C : Q) (eta : positive -> Z -> Q),
    QltS (0 # 1) C ->
    (forall (L : positive) (v N : Z),
       ZleS 0 v -> ZltS v (Z.pow 2 (Z.pos L)) -> ZleS 1 N ->
       QleS (word_freq_oracle bit_oracle L v N) (C * (1 # Pos.pow 2 L) + eta L N)) ->
    (forall (L : positive) (delta : Q),
       QltS (0 # 1) delta ->
       sigT (fun N1 : Z => prod (ZleS 1 N1)
              (forall N : Z, ZleS N1 N -> QleS (eta L N) delta))) ->
    forall (w : positive) (u : Z) (eps : Q),
      ZleS 0 u -> ZltS u (Z.pow 2 (Z.pos w)) -> QltS (0 # 1) eps ->
      sigT (fun N0 : Z => prod (ZleS 1 N0)
             (forall N : Z, ZleS N0 N ->
               QleS (Qabs (word_freq_oracle bit_oracle w u N - (1 # Pos.pow 2 w))) eps)).

(* === Stoneham_04_QuantNormality.v === *)
Theorem stoneham_hotspot_bound :
  forall (K : nat) (L : positive) (v N : Z),
    ZleS 1 (Z.of_nat K) ->
    ZleS 0 v -> ZltS v (Z.pow 2 (Z.pos L)) ->
    ZleS (Z.pow 3 (Z.of_nat K)) N -> ZltS N (Z.pow 3 (Z.of_nat (S K))) ->
    QleS (word_freq_oracle stoneham_bit L v N)
         ((3 # Pos.pow 2 L)
          + inject_Z (3 + Z.of_nat K * (4 + Z.pos L)) / inject_Z (Z.pow 3 (Z.of_nat K))).

Definition stoneham_M (w : positive) (eps : Q) : positive :=
  Z.to_pos (Z.max 1 ((18 * Z.pos w * Z.pos (Qden eps) * Z.pos (Qden eps)
                      + Qnum eps * Qnum eps - 1) / (Qnum eps * Qnum eps))).

Definition stoneham_K0 (w : positive) (eps : Q) : Z :=
  let M := stoneham_M w eps in
  let L := (Z.pos M + Z.pos w - 1)%Z in
  let B := (L + Z.log2_up (5 + L) + Z.log2_up (2 * Z.pos (Qden eps)))%Z in
  (2 * B)%Z.

Definition stoneham_N0 (w : positive) (eps : Q) : Z :=
  Z.pow 3 (stoneham_K0 w eps).

Theorem stoneham_alpha23_normal_Z :
  forall (w : positive) (u : Z) (eps : Q),
    ZleS 0 u -> ZltS u (Z.pow 2 (Z.pos w)) -> QltS (0 # 1) eps ->
    forall N : Z, ZleS (stoneham_N0 w eps) N ->
    QleS (Qabs (word_freq_oracle stoneham_bit w u N - (1 # Pos.pow 2 w))) eps.

(* 对接 C0 统一脊柱接口 *)
Definition stoneham_alpha23_normal : NormalModulus 2%N stoneham_qreal stoneham_non_badic_2. (* Defined. *)

(* === Stoneham_05_PerturbedOrbitBridge.v === *)
Definition stoneham_driver_N (n : N) : Q :=
  if is_pow3_pos_N (n + 1)%N then (1 # Pos.of_N (n + 1)%N) else (0 # 1).

Definition stoneham_perturbed_orbit_N (n : N) : Q :=
  let z := Z.of_N n in
  let K := floor_log3_Z z in
  if (z <? 3)%Z then 0 # 1
  else (Z.modulo (stoneham_P K * Z.pow 2 (z - Z.pow 3 (Z.of_nat K))) (Z.pow 3 (Z.of_nat K))
        # Pos.pow 3 (Pos.of_nat K)).

Theorem stoneham_orbit_rec : forall n : N,
  QeqS (stoneham_perturbed_orbit_N (n + 1)%N)
       (Qfrac ((2 # 1) * stoneham_perturbed_orbit_N n + stoneham_driver_N n)).

Theorem stoneham_orbit_shadowing : forall (n : N) (M : nat),
  NleS 3%N n -> ZleS (Z.of_nat (S (floor_log3_Z (Z.of_N n)))) (Z.of_nat M) ->
  prod (QltS (0 # 1) (Qfrac (Qpow_N (2 # 1) n * stoneham_partial_norm M) - stoneham_perturbed_orbit_N n))
       (QltS (Qfrac (Qpow_N (2 # 1) n * stoneham_partial_norm M) - stoneham_perturbed_orbit_N n)
             (1 # Pos.of_N (n + 1)%N)).

Theorem stoneham_zero_driver_gap : forall (k : nat) (n : N),
  ZleS 1 (Z.of_nat k) ->
  ZleS (Z.pow 3 (Z.of_nat k)) (Z.of_N n) ->
  ZltS (Z.of_N n + 1) (Z.pow 3 (Z.of_nat (S k))) ->
  QeqS (stoneham_driver_N n) (0 # 1).
```

---

### 2.4 C3 右翼 R2：纯 $\mathbb{Q}[i]$ 零公理 BBP ＋ 零 `Obj.magic` 十六进制位抽取器（`C3_*`）

- **绕开 LPO**：BBP 定点数判定 `bbp_try_digit_N` 在保护带 $\Delta \le r \le W-\Delta$ 内直接决定唯一十六进制位；若落入进位歧义带（`BBP_Retry`），则由 C1 非 16-adic 下界 `PiNon16AdicGuard` 保证精度倍增至 $m \le M_{\max}(n)$ 时必触发矛盾而停机，产出全定义 `bbp_pi_hex_digit_N : N -> N`（无 `option`、零 LPO）。
- **零 `Obj.magic`**：运行时核 `C3_BBPExtractorN.v` **完全脱离 `S01..S15`/`Q`/`Real`**，仅用 `N` 与单态代数和 `Inductive BBPRes : Set := BBP_Ok : N -> BBPRes | BBP_Retry : BBPRes.`；证明层仅消费既有 `Real` 定理而不引入多态参数或依赖布尔 `sigT`。
- **防一元 `nat` 爆炸与负余数陷阱**：模幂 `bbp_pow_mod_N` 按二进制 `N`/`positive` 递归，前段/尾段求和用 `N.iter`（栈深 $O(\log n)$），外层倍增循环仅用对数燃料 `S (S (N.to_nat (N.log2 mm)))`（$n=10^{18}$ 仅 $\le 64$ 步）；用无符号平移掩码 `N.land (4*s1 + 4*W - (2*s4 + s5 + s6)) (W - 1)` 杜绝负余数截断。

```coq
(* === C3_QiRing.v: 单态高斯有理环与精确有限块 BBP 恒等式 === *)
Definition Qi : Set := (Q * Q)%type.
Definition qi_add (a b : Qi) : Qi := (fst a + fst b, snd a + snd b).
Definition qi_opp (a : Qi) : Qi := (- fst a, - snd a).
Definition qi_mul (a b : Qi) : Qi := (fst a * fst b - snd a * snd b, fst a * snd b + snd a * fst b).
Definition qi_scale (c : Q) (a : Qi) : Qi := (c * fst a, c * snd a).
Fixpoint qi_pow (a : Qi) (n : nat) : Qi :=
  match n with O => (1, 0) | S m => qi_mul a (qi_pow a m) end.
Definition qi_l1 (a : Qi) : Q := Qabs (fst a) + Qabs (snd a).
Definition qi_z0 : Qi := (1 # 2, 1 # 2).
Definition qi_half : Qi := (1 # 2, 0 # 1).
Definition qi_log_partial (w : Qi) (N : nat) : Qi := (* sum_{n=1}^{N} (1/n) * w^n *).
Definition bbp_block (k : nat) : Q :=
  q_pow (1 # 16) k * (4 / (Z.of_nat (8 * k + 1) # 1) - 2 / (Z.of_nat (8 * k + 4) # 1)
                      - 1 / (Z.of_nat (8 * k + 5) # 1) - 1 / (Z.of_nat (8 * k + 6) # 1)).
Definition bbp_partial (K : nat) : Q := (* sum_{k=0}^{K-1} bbp_block k *).

Lemma qi_z0_pow8 : prod (QeqS (fst (qi_pow qi_z0 8)) (1 # 16)) (QeqS (snd (qi_pow qi_z0 8)) 0).
Lemma qi_z0_l1_bound   : forall m : nat, QleS (qi_l1 (qi_pow qi_z0 m))   (2 * q_pow (3 # 4) m).
Lemma qi_half_l1_bound : forall m : nat, QleS (qi_l1 (qi_pow qi_half m)) (2 * q_pow (3 # 4) m).

Theorem bbp_finite_block_id : forall K : nat,
  QeqS (4 * fst (qi_log_partial qi_z0 (8 * K))
        + 4 * snd (qi_log_partial qi_z0 (8 * K))
        - 2 * fst (qi_log_partial qi_half (4 * K)))
       (bbp_partial K).

(* === C3_QiExpLog.v: 零积分形式导数 + Q[i] 欧拉二项柯西积分裂 === *)
Definition qi_log_re_real (w : Qi) (Hw : forall m : nat, QleS (qi_l1 (qi_pow w m)) (2 * q_pow (3 # 4) m)) : Real.
Definition qi_log_im_real (w : Qi) (Hw : forall m : nat, QleS (qi_l1 (qi_pow w m)) (2 * q_pow (3 # 4) m)) : Real.

Lemma poly_exp_neg_log_coeffs :
  forall (N m : nat), NatLeS 2 m -> NatLeS m N -> QeqS (nth m (poly_EN N) 0) 0.

Lemma qi_exp_neg_log_approx :
  forall (w : Qi) (Hw : forall m : nat, QleS (qi_l1 (qi_pow w m)) (2 * q_pow (3 # 4) m)) (N : nat),
    QleS (qi_l1 (qi_add (qi_exp_partial N (qi_opp (qi_log_partial w N))) (qi_opp (1 - fst w, - snd w))))
         (42 * q_pow (15 # 16) (S N)).

Theorem qi_exp_neg_log_euler :
  forall (w : Qi) (Hw : forall m : nat, QleS (qi_l1 (qi_pow w m)) (2 * q_pow (3 # 4) m)),
    prod
      (real_eq (real_mult (cauchy_real_exp (real_opp (qi_log_re_real w Hw)))
                          (cauchy_real_cos (qi_log_im_real w Hw)))
               (real_const (1 - fst w)))
      (real_eq (real_mult (cauchy_real_exp (real_opp (qi_log_re_real w Hw)))
                          (cauchy_real_sin (qi_log_im_real w Hw)))
               (real_const (snd w))).

(* === C3_BBPIdentity.v: 零 sqrt(2) 零积分 BBP = pi 与精确尾界 === *)
Definition bbp_pi_real : Real.
Theorem qi_log_z0_re_eq_half_ln2 :
  real_eq (real_mult (real_const 2) (qi_log_re_real qi_z0 qi_z0_l1_bound))
          (qi_log_re_real qi_half qi_half_l1_bound).
Theorem qi_log_half_eq_real_log_two : forall H2 : real_lt real_zero (real_const 2),
  real_eq (qi_log_re_real qi_half qi_half_l1_bound) (real_log (real_const 2) H2).
Theorem qi_log_z0_im_eq_pi_quarter :
  real_eq (real_mult (real_const 4) (qi_log_im_real qi_z0 qi_z0_l1_bound)) real_pi_geom.
Theorem bbp_pi_eq_real_pi_geom : real_eq bbp_pi_real real_pi_geom.
Theorem bbp_pi_eq_leibniz_and_machin :
  prod (real_eq bbp_pi_real cauchy_real_pi_leibniz)
       (real_eq bbp_pi_real (real_mult (real_const 4) mach_pi_quarter)).
Theorem bbp_tail_bound_m : forall n m : nat,
  prod (real_lt real_zero (bbp_tail_real n m))
       (real_lt (bbp_tail_real n m)
                (real_const (q_pow (1 # 16) m * (4 / (Z.of_nat (15 * (8 * n + 8 * m + 9)) # 1))))).

(* === C3_BBPExtractorN.v: 零 S01..S15、零 Q/Real 的纯二进制 N 提取核 === *)
Inductive BBPRes : Set :=
| BBP_Ok    : N -> BBPRes
| BBP_Retry : BBPRes.

Definition bbp_pow_mod_N (base exp modulus : N) : N. (* 二进制模幂, Defined. *)
Definition bbp_S_fixed_N (j n m : N) : N.            (* N.iter 定点数求和, Defined. *)
Definition bbp_try_digit_N (n m : N) : BBPRes.       (* 平移掩码无符号模 W=2^(4m), Defined. *)
Definition bbp_init_prec_N (n : N) : N := N.max 6%N (N.div2 (N.log2 (n + 1)%N) + 4)%N.

Fixpoint bbp_search_loop (fuel : nat) (n m m_max : N) : N :=
  match fuel with
  | O => 0%N
  | S fuel' =>
      match bbp_try_digit_N n m with
      | BBP_Ok d  => d
      | BBP_Retry => bbp_search_loop fuel' n (N.min (N.double m) m_max) m_max
      end
  end.

Definition bbp_hex_digit_guarded_N (M_max : N -> N) (n : N) : N :=
  let mm := M_max n in
  bbp_search_loop (S (S (N.to_nat (N.log2 mm)))) n (bbp_init_prec_N n) mm.

Definition bbp_pi_M_max       (n : N) : N := (8 * (n + 1) + 9)%N. (* 对齐 c1_pi_hex_carry_fuel_zz8，兼容 mu=8 与 raw piu_mu ZZ2020；紧 ZZ2020 可取 7*(n+1)+9 *)
Definition bbp_pi_hex_digit_N (n : N) : N := bbp_hex_digit_guarded_N bbp_pi_M_max n.
Definition bbp_pi_hex_window_N (start len : N) : list N. (* Defined. *)

(* === C3_BBPCorrectness.v: 消费 C1 严格 real_lt 守卫证全定义停机并桥接 C0.DigitStream === *)
(* 关键构造性防呆：S02_CauchyComplete.v:586-587 中 real_le := Or real_lt real_eq 为强析取，不可由 C1 闭不等式无 LLPO 推出；
   此处强制采用严格 real_lt（由 c1_carry_guard_sep_strict 的正有理间隙 delta > 0 直接构造，零 LLPO！） *)
Definition PiNon16AdicGuard : Set :=
  sigT (fun M_max : N -> N =>
    prod (forall n : N, NleS 1%N (M_max n))
         (forall (n : N) (p : Z),
           real_lt (real_const (Z.of_N (32 * (4 * n + 4 * M_max n + 5))%N # 1))
                   (real_mult (real_const (Z.pow 16 (Z.of_N (M_max n)) # 1))
                              (real_abs (real_plus (real_mult (real_const (Z.pow 16 (Z.of_N (n + 1)%N) # 1)) real_pi_geom)
                                                   (real_opp (real_const (p # 1)))))))).

Definition bbp_pi_qreal : QReal. (* Defined. 由 bbp_partial 16^-K 几何收敛直接构造 *)

Theorem bbp_hex_digit_total_sound :
  forall (G : PiNon16AdicGuard) (n : N),
    let d := bbp_hex_digit_guarded_N (projT1 G) n in
    prod (NltS d 16%N)
         (sigT (fun K : Z =>
           prod (real_lt (real_const ((16 * K + Z.of_N d)%Z # 1))
                         (real_mult (real_const (Z.pow 16 (Z.of_N (n + 1)%N) # 1)) real_pi_geom))
                (real_lt (real_mult (real_const (Z.pow 16 (Z.of_N (n + 1)%N) # 1)) real_pi_geom)
                         (real_const ((16 * K + Z.of_N d + 1)%Z # 1))))).

Theorem bbp_hex_digit_eq_DigitStream :
  forall (G : PiNon16AdicGuard) (W : NonBadicWitness 16%N bbp_pi_qreal) (n : N),
    NeqS (bbp_hex_digit_guarded_N (projT1 G) n)
         (DigitStream 16%N bbp_pi_qreal W n).
```

---

### 2.5 C4 右翼 R3+R4：Bailey–Crandall 条件正规性 ＋ 障碍对照（`C4_01..04`）

- **绕开 LPO**：`pro_equidist_to_normal` 是纯计算模量函子（输入 `NonBadicWitness` + `EquidistModulus`，输出 `NormalModulus`），不依赖紧致性、子列提取或测度弱收敛；`bbp_*_fails_*` 均通过 O2 定量发散/放大爆破输出构造性空类型 `Empty_set`。
- **零 `Obj.magic`**：经总师裁决 H1/H2，全面复用 `C0_SetOrderQ` 零 Prop 载荷载体（`QleS`/`QltS`/`QeqS`/`ZleS`/`ZltS`/`ZeqS`/`NleS`）与二进制 `N` 轨道接口；`PerturbedRadixOrbit`、`UnamplifiedTailMassSpec` 与 `ApproxZeroWindowPrimRootSpec` 严格单态（零 Type 多态字段），无依赖布尔 `sigT`。
- **防一元 `nat` 爆炸与分母雪崩**：一切底数幂均用 `Z.pow` / `Qpow_N`（C4_02 在入口以一行桥接替换 `UpReqLn2Irrational.v:127` 之 `Nat.pow`）；计算轨 `pro_orbit_exec` 每步末尾强制 `Qred` 防分母指数膨胀，并经 `Qred_correct` 透明桥接规范轨。

```coq
(* === C4_01_PerturbedRadixOrbit.v（复用 C0_SetOrderQ/C0_DigitStream/C0_EquidistNormal/C0_Shadowing） === *)
Definition pro_partial_sum (b : N) (r : N -> Q) (n : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun m acc => acc + r m / Qpow_N (inject_Z (Z.of_N b)) (N.succ m)) n.

Definition pro_orbit_raw (b : N) (r : N -> Q) (n : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun m acc => Qfrac (inject_Z (Z.of_N b) * acc + r m)) n.

Record PerturbedRadixOrbit : Set := mkPRO {
  pro_base          : N;
  pro_base_ge2      : NleS 2%N pro_base;
  pro_driver        : N -> Q;
  pro_target        : QReal;
  pro_tail_bound    : N -> Q;
  pro_tail_nonneg   : forall n : N, QleS 0%Q (pro_tail_bound n);
  pro_tail_spec     : forall n K : N,
    prod (QleS 0%Q (Qpow_N (inject_Z (Z.of_N pro_base)) n
                    * (pro_partial_sum pro_base pro_driver (n + K) - pro_partial_sum pro_base pro_driver n)))
         (QleS (Qpow_N (inject_Z (Z.of_N pro_base)) n
                * (pro_partial_sum pro_base pro_driver (n + K) - pro_partial_sum pro_base pro_driver n))
               (pro_tail_bound n));
  pro_tail_vanish   : forall eps : Q, QltS 0%Q eps ->
    sigT (fun N0 : N => forall n : N, NleS N0 n -> QleS (pro_tail_bound n) eps);
  (* 完整闭合的 QReal 逼近桥：两端同乘 b^n 即逐字对接 C0_Shadowing.shadowed_orbit_implies_normal *)
  pro_target_approx : forall (n k : N),
    QleS (Qabs (qr_approx pro_target k - pro_partial_sum pro_base pro_driver n))
         (pro_tail_bound n / Qpow_N (inject_Z (Z.of_N pro_base)) n + qpow2_neg k)
}.

(* 通用构造器：直接由 pro_partial_sum + pro_tail_spec + pro_tail_vanish 合成 2^-k 速率 QReal 与 pro_target_approx *)
Definition pro_target_from_partial_sum
  (b : N) (Hb : NleS 2%N b) (r : N -> Q) (tb : N -> Q)
  (Hnn : forall n : N, QleS 0%Q (tb n))
  (Hsp : forall n K : N,
    prod (QleS 0%Q (Qpow_N (inject_Z (Z.of_N b)) n * (pro_partial_sum b r (n + K) - pro_partial_sum b r n)))
         (QleS (Qpow_N (inject_Z (Z.of_N b)) n * (pro_partial_sum b r (n + K) - pro_partial_sum b r n)) (tb n)))
  (Hvan : forall eps : Q, QltS 0%Q eps -> sigT (fun N0 : N => forall n : N, NleS N0 n -> QleS (tb n) eps))
  : QReal. (* Defined. *)

Definition pro_orbit (P : PerturbedRadixOrbit) (n : N) : Q :=
  pro_orbit_raw (pro_base P) (pro_driver P) n.

Definition pro_orbit_exec (P : PerturbedRadixOrbit) (n : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun m acc => Qred (Qfrac (inject_Z (Z.of_N (pro_base P)) * acc + pro_driver P m))) n.

Theorem pro_orbit_mod1_partial_sum : forall (P : PerturbedRadixOrbit) (n : N),
  sigT (fun k : Z =>
    QeqS (pro_orbit P n)
         (Qpow_N (inject_Z (Z.of_N (pro_base P))) n
          * pro_partial_sum (pro_base P) (pro_driver P) n - inject_Z k)).

Theorem pro_orbit_shadows_target : forall (P : PerturbedRadixOrbit) (n K : N),
  QleS (Qdist_torus (pro_orbit P n)
                    (Qfrac (Qpow_N (inject_Z (Z.of_N (pro_base P))) n
                            * pro_partial_sum (pro_base P) (pro_driver P) (n + K))))
       (pro_tail_bound P n).

Theorem pro_equidist_to_normal : forall (P : PerturbedRadixOrbit)
  (W : NonBadicWitness (pro_base P) (pro_target P)),
  EquidistModulus (pro_orbit P) ->
  NormalModulus (pro_base P) (pro_target P) W. (* Defined. *)

Theorem equidist_shift_left_1 : forall (u : N -> Q),
  QOrbitOk u -> EquidistModulus u -> EquidistModulus (fun n : N => u (N.succ n)). (* Defined. *)

(* === C4_02_BC_Ln2_CondNormal.v === *)
Definition bbp_ln2_driver (n : N) : Q := Qinv (inject_Z (Z.of_N (N.succ n))).
Definition pro_bbp_ln2 : PerturbedRadixOrbit. (* pro_base:=2%N, tail_bound n := 1/(n+1) *)

Theorem bc_ln2_conditional_normality :
  forall (W : NonBadicWitness 2%N (pro_target pro_bbp_ln2)),
    EquidistModulus (pro_orbit pro_bbp_ln2) ->
    NormalModulus 2%N (pro_target pro_bbp_ln2) W. (* Defined. *)

(* === C4_03_BC_Pi_CondNormal.v === *)
Definition bbp_pi_driver (n : N) : Q :=
  let z := Z.of_N n in
  (4 # 1) / ((8 * z + 1) # 1) - (2 # 1) / ((8 * z + 4) # 1)
  - (1 # 1) / ((8 * z + 5) # 1) - (1 # 1) / ((8 * z + 6) # 1).

Theorem bbp_pi_driver_exact : forall n : N,
  let z := Z.of_N n in
  QeqS (bbp_pi_driver n)
       (((120 * z * z + 151 * z + 47) # 1)
        / (((8 * z + 1) * (2 * z + 1) * (8 * z + 5) * (4 * z + 3)) # 1)).

Definition pro_bbp_pi : PerturbedRadixOrbit. (* pro_base:=16%N, 目标 pi/16, tail_bound n := 1/(4*(n+1)) *)

Theorem bc_pi_conditional_normality :
  forall (W : NonBadicWitness 16%N bbp_pi_qreal),
    EquidistModulus (pro_orbit pro_bbp_pi) ->
    NormalModulus 16%N bbp_pi_qreal W. (* Defined. 经一步左移 {16^(n+1)(pi/16)} = {16^n pi} *)

(* === C4_04_Obstruction_Stoneham_vs_BBP.v: 两层非玩具障碍对照（O1 / O1-bridge / O2 / O3） === *)
Definition driver_window_sum (r : N -> Q) (M len : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q (fun k acc => acc + r (M + k)%N) len.

(* 窗口内动力学放大累计扰动 A(b, r, M, len) := sum_{j=0}^{len-1} b^(len-1-j) * |r(M+j)| *)
Definition amplified_window_err (b : N) (r : N -> Q) (M len : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun k acc => inject_Z (Z.of_N b) * acc + Qabs (r (M + k)%N)) len.

(* Layer 1: 未放大有界尾质量规格（Stoneham 与 BBP(pi) 均满足；BBP(ln 2) 被 O2-a 调和倍增发散证伪！） *)
Record UnamplifiedTailMassSpec (P : PerturbedRadixOrbit) : Set := mkUTMS {
  utms_bound : Q;
  utms_pos   : QltS 0%Q utms_bound;
  utms_tail  : forall (M len : N), NleS 1%N M ->
    QleS (driver_window_sum (fun n => Qabs (pro_driver P n)) M len) utms_bound
}.

(* Layer 2 (定理 O1): 近似静默窗口 + 正阶真原根/大阶周期覆盖规格（修复 B2/B5：正阶 + 最小性 + 密度 + 容忍任意 tol > 0 放大扰动） *)
Record ApproxZeroWindowPrimRootSpec (P : PerturbedRadixOrbit) : Set := mkAZWPR {
  azw_block        : nat -> N;  (* 严格递增块起点 M_k >= 1 *)
  azw_mod          : nat -> Z;  (* 增长模数 q_k >= 2 *)
  azw_ord          : nat -> N;  (* b 模 q_k 真乘法阶 ord_k >= 1 *)
  azw_dens         : N;         (* 大阶/约化剩余密度常数 c >= 1: q_k <= c * ord_k *)
  azw_ratio        : N;         (* 块正密度常数 D >= 1: M_k <= D * (M_{k+1} - M_k) *)
  azw_tol          : Q;         (* 允许的任意有限动力学放大扰动容限 tol > 0 *)
  azw_block_pos    : NleS 1%N (azw_block 0);
  azw_mono         : forall k : nat, NltS (azw_block k) (azw_block (S k));
  azw_mod_ge       : forall k : nat, ZleS 2%Z (azw_mod k);
  azw_ord_pos      : forall k : nat, NleS 1%N (azw_ord k);
  azw_dens_pos     : NleS 1%N azw_dens;
  azw_ratio_pos    : NleS 1%N azw_ratio;
  azw_tol_pos      : QltS 0%Q azw_tol;
  azw_start_coprime: forall k : nat,
    sigT (fun a : Z =>
      prod (QeqS (pro_orbit P (azw_block k)) (inject_Z a / inject_Z (azw_mod k)))
           (ZeqS (Z.gcd a (azw_mod k)) 1%Z));
  (* 真乘法阶（含最小性）+ 大阶覆盖 + 块正密度 *)
  azw_ord_exact    : forall k : nat,
    prod (ZeqS (Z.modulo (Z.pow (Z.of_N (pro_base P)) (Z.of_N (azw_ord k))) (azw_mod k)) 1%Z)
         (forall d : N, NleS 1%N d -> NltS d (azw_ord k) ->
           ZneS (Z.modulo (Z.pow (Z.of_N (pro_base P)) (Z.of_N d)) (azw_mod k)) 1%Z);
  azw_ord_large    : forall k : nat,
    ZleS (azw_mod k) (Z.of_N azw_dens * Z.of_N (azw_ord k))%Z;
  azw_ord_cover    : forall k : nat,
    NleS (azw_ord k) (azw_block (S k) - azw_block k)%N;
  azw_block_dens   : forall k : nat,
    NleS (azw_block k) (azw_ratio * (azw_block (S k) - azw_block k))%N;
  (* 近似动力学静默：窗口 [M_k, M_{k+1}-2] 内放大累计扰动 A(b, r, M_k, M_{k+1}-M_k-1) <= azw_tol *)
  azw_quiet_approx : forall k : nat,
    QleS (amplified_window_err (pro_base P) (pro_driver P)
            (azw_block k) (azw_block (S k) - azw_block k - 1)%N)
         azw_tol;
  azw_mod_unbounded: forall B : Z, sigT (fun k : nat => ZleS B (azw_mod k))
}.

(* 定理 O1-bridge（结构实质桥梁）：凡满足 O1 的动力系统，在每块静默窗内全程被真周期 ord_k >= q_k/c 的纯有理周期轨道在环面距离 <= azw_tol 内锁定 *)
Theorem approx_zero_window_implies_block_shadow :
  forall (P : PerturbedRadixOrbit) (S : ApproxZeroWindowPrimRootSpec P) (k : nat) (t : N),
    NleS t (azw_block P S (S k) - azw_block P S k - 1)%N ->
    let a := projT1 (azw_start_coprime P S k) in
    QleS (Qdist_torus (pro_orbit P (azw_block P S k + t)%N)
                      (Qfrac (Qpow_N (inject_Z (Z.of_N (pro_base P))) t
                              * (inject_Z a / inject_Z (azw_mod P S k)))))
         (azw_tol P S).

Definition pro_stoneham_23 : PerturbedRadixOrbit. (* 来自 Stoneham_05_PerturbedOrbitBridge *)
Theorem stoneham_satisfies_tail_mass : UnamplifiedTailMassSpec pro_stoneham_23. (* utms_bound := 1 # 2 *)
Theorem stoneham_satisfies_O1 : forall tol : Q, QltS 0%Q tol -> ApproxZeroWindowPrimRootSpec pro_stoneham_23. (* 任意小 tol > 0 均满足！azw_dens=2, azw_ratio=1, A=0 <= tol *)

(* 定理 O2-a: BBP(ln 2) 全正 + 零对数调和倍增发散 + 任意容限 T 动力学放大爆破 *)
Theorem bbp_ln2_strict_pos : forall n : N, QltS 0%Q (bbp_ln2_driver n).
Theorem bbp_ln2_harmonic_doubling_diverge : forall (M : N) (K : nat), NleS 1%N M ->
  QleS ((Z.of_nat K) # 2)
       (driver_window_sum bbp_ln2_driver M ((N.pow 2%N (N.of_nat K) - 1) * M)%N).
Theorem bbp_ln2_amplified_blowup : forall (M L T : N),
  NleS 1%N L -> NleS 1%N T ->
  ZltS (Z.of_N T * Z.of_N (N.succ M))%Z (Z.pow 2%Z (Z.of_N (L - 1)%N)) ->
  QltS (inject_Z (Z.of_N T)) (amplified_window_err 2%N bbp_ln2_driver M L).

(* 定理 O2-b: BBP(pi) 满足 Layer 1 有界尾质量，但被 Layer 2 任意容限 T 动力学放大爆破 + 首分量调和发散击穿 *)
Theorem bbp_pi_satisfies_tail_mass : UnamplifiedTailMassSpec pro_bbp_pi. (* utms_bound := 1 # 1，证实净尾和收敛 *)
Theorem bbp_pi_driver_bounds : forall n : N,
  let s := Z.of_N (N.succ n) in
  prod (QleS ((15 # 64) / ((s * s) # 1)) (bbp_pi_driver n))
       (QltS 0%Q (bbp_pi_driver n)).
Theorem bbp_pi_first_comp_diverge : forall (M : N) (K : nat), NleS 1%N M ->
  QleS ((Z.of_nat K) # 4)
       (driver_window_sum (fun n => (4 # 1) / ((8 * Z.of_N n + 1) # 1))
                          M ((N.pow 2%N (N.of_nat K) - 1) * M)%N).
Theorem bbp_pi_amplified_blowup : forall (M L T : N),
  NleS 1%N L -> NleS 1%N T ->
  ZleS (5 * Z.of_N T * Z.of_N (N.succ M) * Z.of_N (N.succ M))%Z (Z.pow 16%Z (Z.of_N (L - 1)%N)) ->
  QltS (inject_Z (Z.of_N T)) (amplified_window_err 16%N bbp_pi_driver M L).

(* 定理 O3: 两层纯 Set 非平凡构造性证伪（全部真实消费 O2 定量发散/放大爆破定理，绝非单点 r_n=0 否定！） *)
Theorem bbp_ln2_fails_tail_mass : UnamplifiedTailMassSpec pro_bbp_ln2 -> Empty_set. (* 消费 bbp_ln2_harmonic_doubling_diverge *)
Theorem bbp_ln2_fails_O1 : ApproxZeroWindowPrimRootSpec pro_bbp_ln2 -> Empty_set. (* 消费 bbp_ln2_amplified_blowup + azw_ord_large + azw_block_dens *)
Theorem bbp_pi_fails_O1  : ApproxZeroWindowPrimRootSpec pro_bbp_pi  -> Empty_set. (* 消费 bbp_pi_amplified_blowup  + azw_ord_large + azw_block_dens *)
```

---

## §3 16 项关键数学与算法校验账（`V-C0-1..V-C4-3` 逐项销账）

### 3.1 16 项校验总销账表

| 校验项 | 校验命题核心 | 数学/算法状态 | 机算与实证依据 | 截获缺陷与架构修正 |
|---|---|---|---|---|
| **V-C0-1** | 零 LPO 非 $b$-adic 见证 $\to$ 无符号 `DigitStream` 与 C1 自动适配 | **已销账** | C0 席 Python `Fraction` 实测 `b∈{2,3,10,16}`, `n∈{0..24}`, $E=7$ 全 `True`；精确还原 $\pi$ 前 24 hex 位 `243f6a8885a308d313198a2e`；区间不变式与字块-轨道等价（$L\in\{1,2,3\}$）全 `True` | 查出 `piu_mu_criterion.v:154-180` 用一元 `q : nat` 及 $q^{\sigma+\tau}$ 指数差；C0 适配器改为二进制 `q : positive` + 无歧义 `imw_alpha` |
| **V-C0-2** | 一致星偏差模量 `EquidistModulus` $\leftrightarrow$ `NormalModulus` 无损互化 | **已销账** | C0 席闭式推导：$L := \mathrm{Pos.size}(\mathrm{Qden}(\varepsilon/3))$ 得 $b^{-L}\le \varepsilon/3$，求和前 $m\le b^L$ 个字块误差 $\le 2\varepsilon/3 < \varepsilon$；附 `grid_to_star_disc`（+$1/M$）与 `star_disc_to_interval`（$\le 2 D_N^*$） | 锁定单参数 `Q -> N` 一致星偏差优于逐区间 `N0(a,c,eps)`，与 C2 计数误差 $\le 4/3$ 及 C4 shadowing 零摩擦对接 |
| **V-C0-3** | 定量 `shadowing_preserves_equidist` 边界缓冲闭式解析式 | **已销账** | C0 席四情形推导 + 对抗 0/1 跳变检验（`max err/eps = 0.0326`）+ $40\times 40\times 41 = 65,600$ 组 `(u,v,t)` 全量穷举点态检验 `True` | 拦截线性距离跨界跳变缺陷，统一环面距离 `Qdist_torus` 与 $\delta=\varepsilon/4, \varepsilon_1=\varepsilon/8$ 最优 2 幂缓冲分配 |
| **V-C1-1** | 无缝吃 `piu_mu_criterion` 与全程纯 `Z.pow` 整幂 | **已销账** | C1 席实读 Set/Main 双仓 `piu_mu_criterion.v` 与 `Main/piu_zz_e_carrier.v:56-62`；推导无 `rpow`/无 `log` 整幂界 $M_{\mathrm{den}}^\tau b^{\tau L} \le M_{\mathrm{num}}^\tau b^{E N}$ | 查实 Set 仓 L158/173 `dval` 参数倒置（与 Main 仓差）及 $E=\sigma+\tau$ vs $E=\sigma_{\mathrm{std}}$ 双口径，对称解耦并立双轨适配 |
| **V-C1-2** | 双侧 $0$/$(b-1)$-游程线性界精确常数与 C3 进位保护燃料 | **已销账** | 主会话机算 #3 + C1 席及合卷复核 Python 精确验算：$2\kappa = 71663616$ 下 $b=2/10/16$ 精确 $C_b = 27/8/7$；C3 进位保护计入线性误差因子 $32(4n+4M+5)$ 后，严格盈余燃料 `zz71032`: $7(n+1)+9$（$\min\Delta\log_{16}=+0.5960$）、`zz8`: $8(n+1)+9$（$+0.6789/+0.5757$）、`hcage`: $10(n+1)+9$（$+0.1414$）全 $n\ge 0$ 严格通过 | 补齐 off-by-one 防呆（扫描取 $L_{\max}+1$）；**B1 修复**：修正旧燃料遗漏 $32(4n+4M+5)$ 误差因子导致的负盈余 bug 并彻底统一 C1/C3 口径 |
| **V-C1-3** | 周期块/临界指数界与零 `Obj.magic` 可提取 `next_diff_digit` 见证 | **已销账** | C1 席 Python `Fraction` 100/100 随机 `(b,s,p,W)` 样本零误差验证有限裂项恒等式；$s=0,p=10$ 实算 $\pi(\mu=8)$ 为 106/87/86、$\pi(\text{ZZ2020})$ 为 98/79/78、$\sqrt{3}$ 为 21/20/20 | 设计 `positive` 结构二分扫描器（栈深 $O(\log L_{\max})$）；**B4 修复**：撤除无界 `*_nat` 提取入口，全线改为纯二进制 `N`（`c1_find_diff_digit_N`/`c1_next_diff_digit_N`/`c1_next_period_break_N`） |
| **V-C2-1** | Stoneham $\alpha_{2,3}$ 定义、几何尾界、零进位与 `NonBadicWitness` | **已销账** | C2 席 Python `Fraction` 验算 $K=1..6$ 恒有 $P_K \equiv 1 \pmod 3$；$K=1..3$（$m=3..80$）精确零进位 100% 成立；初等下界 $\ge 1/(2\cdot 3^K 2^{3^K})$ | 以通分范式 $P_K / (3^K 2^{3^K})$ 消除 `Qplus` 链分母膨胀 |
| **V-C2-2** | 2 是模 $3^k$ 原根的纯 `ZArith` 证明与单周期误差 | **已销账** | 主会话机算 #2（$k=1..6$ 全 `True`，误差 max $1.25 \le 2$）+ C2 席提升引理 $q_k \equiv 1 \pmod 3$（$k=1..7$ 全真）+ 零群论纯整数误差界 $\le 4/3 < 2$ | 强化提升引理保留 $q_k \equiv 1 \pmod 3$ 不变量，直接堵死两极大真因子 $3^{k-1}$ 与 $2\cdot 3^{k-2}$ |
| **V-C2-3** | 显式定量收敛模量 `NormalModulus 2 alpha_23` | **已销账** | C2 席 Python 验算全范围热点界（$L=1..4, K=2..4, N\in[9,239]$）、二进位独立性（$w=1..3, M=2,4,6$）、$3+K(4+L)\le (4+L)2^K$（$K=1..49$）与样本门槛（$w=1,\varepsilon=1/10 \implies M=1800, K_0=3632$） | **截获并根治致命陷阱**：驳斥 $T_K/N \to 0$ 误判，改用全构造性定量 $L^2$ 热点定理 + 双轨无 `log` 闭式 `stoneham_K0`/`stoneham_N0` |
| **V-C2-4** | $\alpha_{2,3}$ 对接 C4 `PerturbedRadixOrbit` 黄金正例 | **已销账** | 主会话机算 #4（零间隙 $2\cdot 3^k - 1$）+ C2 席 Python `Fraction` 验算 $n=1..242$ 闭式递推 100% 吻合、$n=3..242$ 无缠绕界 $0 < x_n - y_n < 1/(n+1)$ 全真 | 依托 V-C2-1 零进位定理消除 Stoneham 轨道 $0/1$ 跨界翻转 |
| **V-C3-1** | 纯 $\mathbb{Q}[i]$ $\bmod 8$ 恒等式 + 零积分零 $\sqrt{2}$ 闭合 BBP = $\pi$ | **已销账** | C3 席 Python `Fraction` 精确验证 8 维系数 `['4','0','0','-2','-1','-1','0','0']`、有限块恒等式（$K=1,2,5,10$）、多项式系数 $c_{2..N}=0$（$N=2,4,6,8$）、优级数界与 $N=8$ 分裂误差 $2.72\times 10^{-10} \le 3.21$ | **定位并修复主会话脚本 Bug 1**（漏乘因子 2 致 `False`）；给出四步零积分零 $\sqrt{2}$ 零 `mach_atan_add` 闭环直连 `S10.cos_pi_half_unique` |
| **V-C3-2** | 纯 `N` 抽取算法、尾项界与 C1 停机护栏闭合 | **已销账** | 主会话机算 #1 尾界 + C3 席与合卷复核 Python 验算合并项正性（$k=0..19$）、$n\in[0,10^6]$ 严格正盈余矛盾触发（$M_{\max}=7/8/10\cdot(n+1)+9$）、对照 Machin 1200 位验证前 40 位 + `[100..107]`/`[500..507]`/`[1000..1007]` + 进位位 `n=46` 100% 吻合 | **修复主会话 Bug 2**（无符号平移掩码 `xhat`）；**B3(a) 修复**：实核 `S02_CauchyComplete.v:586-587` `real_le` 为强析取，将 `PiNon16AdicGuard` 升级为严格 `real_lt`（由 B1 正盈余零 LLPO 构造） |
| **V-C3-3** | `gate6`/`gate7` 零 `Obj.magic` 独立提取与自检规格 | **已销账** | C3 席源码审计 `CONSTRAINTS.md` v1.3、`gate6_statement_census.py`、`gate7_extract_run.py`、`DTPT_Extract.v`（注：遵守零编译纪律，未执行 `coqc`/`ocamlc` 实编） | 将 `C3_BBPExtractorN` 与 `S01..S15` 彻底物理隔离；暴露本机缺少 `ocamlc` PATH 问题并指定 CI 验收方案 |
| **V-C4-1** | 抽象动力接口 `PerturbedRadixOrbit` 统一三大实例 | **已销账** | C4 席核读 `UpReqLn2Irrational.v:127-292` + Python `Fraction` 验算 Stoneham $m=1..4$ 五项结构不变量全 `True` | 固定 $x_0=0, \alpha_{\mathrm{eff}}=\sum r_k/b^{k+1}$，用 $\pi/16$ + 一步左移对齐 BBP($\pi$)；**B3(b) 修复**：以完整 `pro_target_approx` 与 `pro_target_from_partial_sum` 彻底闭合 `QReal` 桥接 |
| **V-C4-2** | 环面跟踪误差界与条件正规性定量传递链 | **已销账** | C4 席 Python `Fraction`/Decimal-80 验算 BBP($\ln 2$) $n=1..100$（$\max (n+1)d_T = 0.990381 < 1$）与 BBP($\pi$) 多项式恒等式 $T_n \le 1/(15(n+1)^2)$（$n=1..40$ 实测 $\max = 0.495559 \le 1$, $T_0 \le 63/320 < 1/4$） | **截获并根治欧氏距离 wrap-around 假命题**（BBP($\ln 2$) $n=4,15,93..95$ 越界），统一环面距离 `Qdist_torus` |
| **V-C4-3** | 非玩具化两层障碍分离定理 O1 / O1-bridge / O2 / O3 | **已销账** | 主会话机算 #4 + C4 席与合卷复核 Python 验算：$64(n+1)^2\mathrm{Num}(P)-15\mathrm{Den}(P)>0$、Stoneham $k=0..5$ 全不变量（$\mathcal{A}=0\le\theta$）、BBP($\pi$) 初等拆解 $16^{L-1}=2^{2(L-1)}\cdot 4^{L-1}>5TR^2(L+1)^2$（$L\ge 4+\mathrm{bitlen}(5TR^2)$）与 BBP($\ln 2$) $2^{L-1}>TR(L+1)$（$L\ge 4+2\cdot\mathrm{bitlen}(TR)$）全 `True` | **截获并修正 BBP($\pi$) 尾和发散假命题**；**B2/B5 修复**：升级 O1 为含正阶/真阶最小性/原根密度/块正密度/任意 $\theta>0$ 放大容忍的 `ApproxZeroWindowPrimRootSpec` + O1-bridge，使 O3 必须真实消费 O2 调和发散与放大爆破完成证伪 |

---

### 3.2 五项核心数学与算法深度校验详录

#### 详录 1 · C0 定量环面 `shadowing_preserves_equidist` 闭式解析式（`V-C0-3`）

设 $x, y : \mathbb{N} \to \mathbb{Q} \cap [0,1)$ 满足 `QOrbitOk`，给定一致星偏差模量 $E_x$（即 $N \ge N_0(\varepsilon_1) \implies \forall t \in [0,1],\; |C_N(x,t)/N - t| \le \varepsilon_1$）与环面跟踪模量 `ShadowingModulus`（即 $n \ge M = M_\eta(\delta) \implies d_{\mathbb{T}}(x_n, y_n) \le \delta$，其中 $d_{\mathbb{T}}(u,v) = \min(|u-v|, 1-|u-v|)$）。

1. **防 0/1 跨界质量泄露四情形分析**（仅需至多 2 个前缀区间 `[0, t)`，零额外倍率损耗）：
   - **上界（控制 $C_N(y,t)/N - t$）**：
     - *退化情形 A1（$t + 2\delta \ge 1$）*：$C_N(y,t)/N - t \le 1 - t \le 2\delta$。
     - *非退化情形 A2（$t + 2\delta < 1$）*：对 $n \ge M$，若 $y_n < t$ 且 $x_n \in [t+\delta, 1-\delta)$，则 $x_n - y_n > \delta$ 且 $1 - (x_n - y_n) = (1-x_n)+y_n > \delta$，与 $d_{\mathbb{T}}(x_n, y_n)\le \delta$ 矛盾。因此落入 $[0,t)$ 的 $y_n$ 除前 $M$ 项外必位于 $[t+\delta, 1-\delta)$ 之外，得
       $$C_N(y,t) \le M + \bigl(N - (C_N(x, 1-\delta) - C_N(x, t+\delta))\bigr) \le M + N(t + 2\delta + 2\varepsilon_1).$$
   - **下界（控制 $t - C_N(y,t)/N$）**：
     - *退化情形 B1（$t \le 2\delta$）*：$t - C_N(y,t)/N \le t \le 2\delta$。
     - *非退化情形 B2（$t > 2\delta$）*：对 $n \ge M$，若 $x_n \in [\delta, t-\delta)$ 且 $y_n \ge t$（结合 $y_n < 1$），则 $y_n - x_n > \delta$ 且 $(1-y_n)+x_n > \delta$，矛盾。故
       $$C_N(y,t) \ge \bigl(C_N(x, t-\delta) - C_N(x, \delta)\bigr) - M \ge N(t - 2\delta - 2\varepsilon_1) - M.$$
   - **四情形统一误差界**：对一切 $N \ge \max(N_0(\varepsilon_1), M)$ 与 $t \in \mathbb{Q} \cap [0,1]$，
     $$\left|\frac{C_N(y,t)}{N} - t\right| \le \frac{M}{N} + 2\delta + 2\varepsilon_1.$$

2. **最优 2 幂缓冲分配与纯 `Z`/`N` 闭式输出模量 $N_0'(\varepsilon)$**：
   - 当 $\varepsilon \ge 1$，取 $N_0'(\varepsilon) := 1$；
   - 当 $0 < \varepsilon < 1$，取缓冲带 $\delta := \varepsilon/4$、$\varepsilon_1 := \varepsilon/8$、$M := M_\eta(\varepsilon/4)$、整数上取整
     $$N_{\mathrm{tail}} := \left\lceil \frac{4 M \cdot \mathrm{Qden}(\varepsilon)}{\mathrm{Qnum}(\varepsilon)} \right\rceil = \left\lfloor \frac{4 M \cdot \mathrm{Qden}(\varepsilon) + \mathrm{Qnum}(\varepsilon) - 1}{\mathrm{Qnum}(\varepsilon)} \right\rfloor$$
     自动保证 $M/N_{\mathrm{tail}} \le \varepsilon/4$ 且 $N_{\mathrm{tail}} \ge 4M \ge M$；最终闭式模量
     $$N_0'(\varepsilon) := \max\!\bigl(1,\; N_0(\varepsilon/8),\; N_{\mathrm{tail}}\bigr)$$
     使总误差 $\le \varepsilon/4 + 2(\varepsilon/4) + 2(\varepsilon/8) = \varepsilon$（对 $O(1/n)$ 扰动给出常数 $16C/\varepsilon^2$，优于三等分 $18C/\varepsilon^2$）。

---

#### 详录 2 · C1 无 `log` 整数幂游程界、周期块界与 `piu_mu_criterion` 精确账（`V-C1-1..3`）

1. **核心整幂界面与 `piu_mu_criterion` 精确换算**：
   统一以 $|qx - p|^\tau q^E \ge (M_{\mathrm{den}}/M_{\mathrm{num}})^\tau$（$M_{\mathrm{num}}/M_{\mathrm{den}} = 2\kappa = 1/c_0$, 有效指数 $\mu = 1 + E/\tau$）参数化：
   - **轨道 A（标准 $\mu = 1 + \sigma_{\mathrm{std}}/\tau$ 证书）**：取 $E = \sigma_{\mathrm{std}}$（ZZ2020 $\mu(\pi) \le 7.103206 \implies E = 6103206, \tau = 10^6$，斜率 $E/\tau = 6.103206$）。
   - **轨道 B（直吃 `piu_mu_criterion.piu_mu_MuBound`）**：因定理正文（L156–159）为 $(1/2)^\tau \le \kappa^\tau |qx-p|^\tau q^{\sigma+\tau}$，对应 $E = \sigma + \tau$（如 `Main/piu_zz_e_carrier.v:56-62` 取 $\sigma=12,\tau=2 \implies E=14, \mu_{\mathrm{eff}}=8$，斜率 $7$；`planb1_hcage` 取 $\sigma=17,\tau=2 \implies E=19$，斜率 $9.5$）。
   - **轨道 C（无条件立即可跑旗舰 $\sqrt{3}$）**：消费 `UpReqSqrt3Irrational.is3_no_sqrt3`，取 $E=1, \tau=1, M_{\mathrm{num}}=4, M_{\mathrm{den}}=1$（零前提）。

2. **双侧 $0/(b-1)$-游程无 `log` 精确整幂界与线性化**：
   - 连续 $L$ 个 `0`（$d_{N+1}=\dots=d_{N+L}=0$）：$P_{N+L} = P_N b^L \implies |b^N x - P_N| \le b^{-L}$；
   - 连续 $L$ 个 $b-1$（$d_{N+1}=\dots=d_{N+L}=b-1$）：由有限几何和 $\sum_{j=1}^L (b-1)b^{L-j} = b^L - 1$ 得 $P_{N+L} = (P_N+1)b^L - 1 \implies |b^N x - (P_N+1)| \le b^{-L}$（双侧完全对称，零常数损失）；
   - 取 $q = b^N$ 代入并去分母，得**零 `rpow`/零 `log` 精确 `Z.pow` 不等式**：
     $$M_{\mathrm{den}}^\tau \cdot b^{\tau L} \le M_{\mathrm{num}}^\tau \cdot b^{E N}.$$
   - 给定任一整数见证 $M_{\mathrm{num}} \le M_{\mathrm{den}} \cdot b^{C_b}$（可经 `vm_compute` 验或用通用闭式 `c1_log2_cap_Z`：$C_{b,\log_2} = \lfloor (\lfloor\log_2 \lceil M_{\mathrm{num}}/M_{\mathrm{den}}\rceil\rfloor + \lfloor\log_2 b\rfloor) / \lfloor\log_2 b\rfloor \rfloor$），由 `Z.pow_le_mono_r_iff` 立得
     $$L \le \left\lfloor \frac{E N}{\tau} \right\rfloor + C_b.$$
   - **实算对账**（$2\kappa = 71663616$）：$b \in \{2, 10, 16\}$ 精确常数 $C_b = 27 / 8 / 7$（`c1_log2_cap_Z` 给 $27 / 9 / 7$），故 ZZ2020 给 $L \le 6.103206 N + \{27, 8, 7\}$（与主会话机算 #3 完全一致），`piu_zz_e_carrier` 给 $L \le 7N + \{27, 8, 7\}$，无条件 $\sqrt{3}$ 给 $C_b = 2/1/1$（$N=100$ 时 $L_{\max}=102/100/100$）。扫描下一不同位燃料须取 $L_{\max} + 1$ 防 off-by-one。
   - **C3 进位保护燃料严格盈余校准（B1 修复）**：对接 C3 `PiNon16AdicGuard` 时，除游程上界外必须吸收随 $n$ 线性增长的定点误差因子 $32(4n+4M+5)$，即需严格满足 $(2\kappa)^\tau \cdot (32(4n+4M+5))^\tau < 16^{\tau M - E(n+1)}$。合卷复核 Python 精确验算 $n \in [0, 500) \cup \{10^3, 10^4, 10^5, 10^6\}$ 证实：仅按游程上界 $+2$ 取值（如 $\mu=8$ 取 $7(n+1)+9$ 或 ZZ2020 取 $\lfloor 6.103206(n+1)\rfloor+9$）在 $n=0$ 即失败且 $n\to\infty$ 时盈余发散至 $-\infty$；将斜率上取整一级后三档燃料全 $n\ge 0$ 严格成立正盈余（最坏点均在 $n=0$，之后按指数级递增）：
     - `c1_pi_hex_carry_fuel_zz71032(n) = 7*(n+1)+9`（ZZ2020 $E/\tau=6.103206$）：$\min \Delta\log_{16} = +0.595979 > 0$；
     - `c1_pi_hex_carry_fuel_zz8(n) = 8*(n+1)+9`（$\mu=8$ / raw `piu_mu` $7.103206$）：$\min \Delta\log_{16} = +0.678859 / +0.575653 > 0$；
     - `c1_pi_hex_carry_fuel_hcage(n) = 10*(n+1)+9`（`planb1_hcage` $E/\tau=9.5$）：$\min \Delta\log_{16} = +0.141353 > 0$。

3. **前缀周期块有限裂项恒等式与临界指数界**：
   - 对前缀 $s\ge 0$、周期 $p\ge 1$、覆盖长 $W\ge p$，令 $u = P_s(b^p-1)+B_{\mathrm{val}}$、$q = b^s(b^p-1) \ge 1$。无需无穷循环小数级数，纯 `Z` 有限裂项恒等式
     $$(b^p - 1)\bigl(b^{s+W}(u/q) - P_{s+W}\bigr) = B_{\mathrm{rot}} \in [0, b^p - 1]$$
     直接导出 $|x - u/q| \le b^{-(s+W)}$ 与 $|qx - u| \le (b^p-1)/b^W$。
   - 代入整幂界得精确无 `log` 不等式：
     $$M_{\mathrm{den}}^\tau \cdot b^{\tau W} \le M_{\mathrm{num}}^\tau \cdot b^{Es} (b^p - 1)^{E+\tau} < M_{\mathrm{num}}^\tau \cdot b^{Es + (E+\tau)p}$$
     从而线性化得严格上界 $W \le \lfloor (Es + (E+\tau)p + \tau C_b - 1)/\tau \rfloor$，即 Adamczewski–Bugeaud 丢番图指数界 $s + W \le \mu(s+p) + C_b$（$p=1$ 时自动覆盖全部任意常数数字 $d$-游程）。

---

#### 详录 3 · C2 Stoneham $\alpha_{2,3}$ 跨块混合占比陷阱根治与显式 `NormalModulus` 闭式公式（`V-C2-1..4`）

1. **已拦截的致命陷阱（为何不可用单块不完整周期分解）**：
   对于 $\alpha_{2,3} = \sum_{k=1}^\infty \frac{1}{3^k 2^{3^k}}$，第 $K$ 块 $[3^K, 3^{K+1})$ 长度 $2\cdot 3^K$ 恰好等于 $3$ 个完整周期 $T_K = 2\cdot 3^{K-1}$（由 $\operatorname{ord}_{3^K}(2) = 2\cdot 3^{K-1}$ 经提升引理 $2^{2\cdot 3^{k-1}} = 1 + q_k 3^k,\; q_k\equiv 1\pmod 3$ 证得，且单周期字计数满足纯整数紧界 $|3\cdot 2^w C_k(u) - 2\cdot 3^k| \le 4\cdot 2^w$，误差 $\le 4/3 < 2$）。因此对任意 $N \in [3^K, 3^{K+1})$：
   - 末段不完整周期占比 $T_K / N \in (2/9, 2/3]$，**永不趋于 0**（Python 实测 $k=5, L=T/2$ 单比特偏差达 $0.105$）；
   - 前缀 $[0, 3^K)/N \ge 1/3$ 亦不趋于 0。

2. **构造性定量 $L^2$ 热点定理闭环（零 `Reals`、零遍历论、零 `sqrt`、零 Korobov 复指数和）**：
   - **步骤 A（全范围单边热点上界，覆盖所有 $N \in [3^K, 3^{K+1})$）**：将 $[0, N)$ 向上放大至完整历史块并集 $[0, 3) \cup \bigcup_{j=1}^K [3^j, 3^{j+1})$。每块 $[3^j, 3^{j+1})$ 含 $3$ 个完整周期且由精确零进位定理 `stoneham_floor_exact` 保证仅块尾至多 $L$ 个跨块字受进位影响，单周期字计数 $\le T_j 2^{-L} + 4/3$，求和并除以 $N \ge 3^K$ 直接得对任意字长 $L \ge 1$ 与任意 $L$-字 $v$：
     $$\mu_N(J_v) \le 3\cdot 2^{-L} + \frac{3 + K(4 + L)}{3^K}.$$
   - **步骤 B（$M$-步 Cesàro 平均 + 纯符号二进位独立性 + 平方 Cauchy–Schwarz）**：对目标 $w$-字 $u$ 令指示偏差 $f(z) = \mathbf{1}_u(z) - 2^{-w}$、$L = M + w - 1$、$A_M f(z) = \frac{1}{M}\sum_{r=0}^{M-1} f(\sigma^r z)$。
     - 望远镜误差：$\left|\frac{1}{N}\sum_{n=0}^{N-1} f(x_n) - \frac{1}{N}\sum_{n=0}^{N-1} A_M f(x_n)\right| \le \frac{M}{2N}$；
     - 热点放大：$\frac{1}{N}\sum_{n=0}^{N-1} |A_M f(x_n)| \le 3\cdot \mathbb{E}_{\mathrm{unif}}[|A_M f|] + 2^L \cdot \frac{3 + K(4+L)}{3^K}$；
     - 纯符号二进位 Fubini 独立性（绝不展开 $2^L$ 项）：仅当 $|r-r'| < w$ 时 $f(\sigma^r z)$ 与 $f(\sigma^{r'} z)$ 相关，得 $\mathbb{E}_{\mathrm{unif}}[(A_M f)^2] \le \frac{w}{2M}$；
     - 平方 Cauchy–Schwarz（零 `sqrt`）：$(\mathbb{E}_{\mathrm{unif}}[|A_M f|])^2 \le \mathbb{E}_{\mathrm{unif}}[(A_M f)^2] \le \frac{w}{2M}$，取
       $$M := \left\lceil \frac{18 w}{\varepsilon^2} \right\rceil \implies \left(3\cdot \mathbb{E}_{\mathrm{unif}}[|A_M f|]\right)^2 \le \frac{9w}{2M} \le \left(\frac{\varepsilon}{2}\right)^2 \implies 3\cdot \mathbb{E}_{\mathrm{unif}}[|A_M f|] \le \frac{\varepsilon}{2}.$$
   - **步骤 C（纯整数无 `log` 显式双轨闭式模量）**：利用初等不等式 $3 + K(4+L) \le (4+L)2^K$（$\forall K\ge 1$）与 $(3/2)^2 = 9/4 > 2$，令
     $$L = M + w - 1, \qquad B = L + \lceil\log_2(5+L)\rceil + \lceil\log_2(2\cdot\mathrm{Qden}(\varepsilon))\rceil, \qquad K_0(w,\varepsilon) := 2B, \qquad N_0(w,\varepsilon) := 3^{K_0(w,\varepsilon)},$$
     即可对全部 $N \ge N_0(w,\varepsilon)$ 推出第二项与望远镜项之和 $\le \varepsilon/2$，从而 $|\mathrm{freq}_N(u) - 2^{-w}| \le \varepsilon$（实算示例：$w=1,\varepsilon=1/2 \implies M=72, K_0=162$；$w=1,\varepsilon=1/10 \implies M=1800, K_0=3632$，bitlen $\le 5756$）。

---

#### 详录 4 · C3 纯 $\mathbb{Q}[i]$ BBP 恒等式零积分证明路线与全定义抽取器（`V-C3-1..3`）

1. **有限块精确 $\mathbb{Q}[i]$ $\bmod 8$ 恒等式（含主会话 Bug 1 纠偏）**：
   取单一高斯有理数 $z_0 = \frac{1+i}{2} \in \mathbb{Q}[i]$（满足 $z_0^8 = \frac{1}{16}$）。注意 $-2\sum_{m=1}^{4K}\frac{(1/2)^m}{m} = -4\sum_{m=1}^{4K}\frac{(1/2)^m}{2m}$（对齐 $n = 2m = 8k + 2s$ 时**必须含因子 2**；主会话脚本漏乘该因子 2 致偶数位出错）。对每个有限块 $K \ge 1$，8 维 $\bmod 8$ 系数向量精确等于 `[4, 0, 0, -2, -1, -1, 0, 0]`，从而在 $\mathbb{Q}$ 上逐块成立精确有限恒等式（**无需无穷级数重排**）：
   $$4\operatorname{Re}\!\left(\sum_{n=1}^{8K}\frac{z_0^n}{n}\right) + 4\operatorname{Im}\!\left(\sum_{n=1}^{8K}\frac{z_0^n}{n}\right) - 2\sum_{m=1}^{4K}\frac{(1/2)^m}{m} \;\equiv_{\mathbb{Q}}\; \sum_{k=0}^{K-1}\frac{1}{16^k}\!\left(\frac{4}{8k+1}-\frac{2}{8k+4}-\frac{1}{8k+5}-\frac{1}{8k+6}\right).$$

2. **四步零积分、零 $\sqrt{2}$、零 `mach_atan_add` 闭合路径（直连仓内既有定理）**：
   - **Step 1（`list Q` 有限多项式形式导数）**：令 $L_N(T) = -\sum_{n=1}^N \frac{T^n}{n}$、$E_N(T) = \sum_{j=0}^N \frac{L_N(T)^j}{j!}$。纯代数形式导数 $D(L_N) = -\frac{1-T^N}{1-T}$ 与 $T^N \mid L_N^N$ 给出 $(1-T)D(E_N) \equiv -E_N \pmod{T^N}$，即 $(m+1)c_{m+1} = (m-1)c_m$，直接推得 $c_0=1, c_1=-1, c_{2..N}=0$。
   - **Step 2（无 $\sqrt{2}$ $\ell_1$ 优级数）**：对 $w \in \{z_0, 1/2\}$ 均满足 $\|w^m\|_1 \le 2(3/4)^m$（因 $(3/4)^2 = 9/16 > 1/2$，彻底消灭 $\sqrt{2}$）；正系数优级数 $L_N^+(4/5) \le 12/5 < 3$ 且 $E_N^+(4/5) < e^3 < 21$，得 $\|E_N(w) - (1-w)\|_1 \le 42(15/16)^{N+1} \to 0$。
   - **Step 3（纯 $\mathbb{Q}[i]$ 欧拉二项柯西积分裂）**：复刻 `S07_RealSetoidExpLog.v:1630-2525` (`exp_cauchy_swap`/`cauchy_real_exp_plus`) 并对齐 `S03_QExp.v:1320` 与 `S10_KVQuantTrig.v:1211-1230,2425-2431`，直接导出 $e^{-A}\cos B = 1 - \operatorname{Re} w$ 与 $e^{-A}\sin B = \operatorname{Im} w$。
   - **Step 4（最小既有定理闭环）**：
     - 取 $w = 1/2$ 得 $e^{-L_{1/2}} = 1/2$；取 $w = z_0$ 得 $e^{-A}\cos B = e^{-A}\sin B = 1/2$；
     - 平方相加套 `S10_KVQuantTrig.v:6639` (`real_cos_sq_plus_sin_sq_one`) + `S07:2525` (`cauchy_real_exp_plus`) 得 $e^{-2A} = 1/2 = e^{-L_{1/2}}$，经 `S07:6420` 范式（`cauchy_real_exp_mono` + `real_weak_trich`）证 **$2A = L_{1/2} = \ln 2$**；
     - 同乘 $e^A$ 得 $\sin B = \cos B$，套 `S11_TP3B5.v:1090` (`real_sin_eq_cos_cos_two_zero`) 得 $\cos(2B) = 0$；对 8 项和 $B_8 = 109/140$ 加尾界 $\le 1/48$ 做小深度 `vm_compute` 证 $2B \in [1.5155, 1.5988] \subset (3/2, 5/3)$，直接套 `S10_KVQuantTrig.v:8769` (`cos_pi_half_unique`) 证 $2B = \mathrm{cos\_pi\_half}$，即 **$4B = \mathrm{real\_pi\_geom}$**（`S10:8703`），并经 `LW3ExclusionCalc.v:212` 与 `mach_fold_chain.v:188` 全线连通 `cauchy_real_pi_leibniz` 与 `4*mach_pi_quarter`。

3. **精确合并项尾界、无符号平移掩码与 C1 停机守卫**：
   - 合并项恒等式 $\frac{4}{8k+1}-\frac{2}{8k+4}-\frac{1}{8k+5}-\frac{1}{8k+6} = \frac{120k^2+151k+47}{(8k+1)(2k+1)(8k+5)(4k+3)} > 0$，给出 $m$ 步尾和界 $0 < R_{\mathrm{BBP}}^{(m)}(n) < \frac{4}{15\cdot 16^m(8n+8m+9)} < \frac{1}{30\cdot 16^m}$。
   - 取 $W = 2^{4m} = 16^m$，纯 `N` 平移掩码 `xhat := N.land (4*s1 + 4*W - (2*s4 + s5 + s6)) (W - 1)` 恒非负且总误差 $< E(n,m)/W$（$E(n,m) = 4(n+m+1)+1$）；乘 16 得 $d = (16\widehat{X})\div W,\; r = (16\widehat{X})\bmod W,\; \Delta = 16 E(n,m)$：
     - 若 $\Delta \le r \le W - \Delta$（`BBP_Ok d`），严格夹逼 $d < 16\{16^n\pi\} < d+1$；
     - 若落入歧义带（`BBP_Retry`），必存在 $p\in\mathbb{Z}$ 使 $|16^{n+1}\pi - p| < 32(4n+4m+5)/16^m$；
     - 消费 C1 严格 `real_lt` 守卫 `PiNon16AdicGuard`（一手源码核查 `S02_CauchyComplete.v:582-587` 证实 `real_le := Or real_lt real_eq` 为构造性强析取，不可由 C1 `QleS` 无 LLPO 推出；借助详录 2 经机算验证的正盈余 $\min\Delta\log_{16} \ge +0.1414$，经 `c1_carry_guard_sep_strict` 直接产出正有理间隙 $\delta > 0$ 并零 LLPO 构造 `real_lt`）：对全部 $n \ge 0$，`zz71032` 取 $M_{\max}(n)=7(n+1)+9$、`zz8`（$\mu=8$ 及原始 `piu_mu_criterion` 松弛）取 $M_{\max}(n)=8(n+1)+9$、`hcage` 取 $M_{\max}(n)=10(n+1)+9$ 均与 `bbp_try_retry_near_int` 触发 `real_lt_trans` + `real_lt_irrefl` 严格矛盾，保证对数燃料倍增循环必停机（实际 99.9999% 情形在第 1 步即停机）。

---

#### 详录 5 · C4 `PerturbedRadixOrbit` 统一接口与非玩具化 O1/O2/O3 障碍分离定理（`V-C4-1..3`）

1. **三实例统一接口对齐与 `pro_target_approx` 无缝桥接**：
   固定初值 $x_0 = 0$、递推 $x_{n+1} = \{b x_n + r_n\}$、目标 $\alpha_{\mathrm{eff}} = \sum_{k=0}^\infty r_k / b^{k+1}$ 及闭合逼近字段 `pro_target_approx`：$| \mathrm{qr\_approx}(\mathrm{pro\_target}, k) - S_n | \le \mathrm{pro\_tail\_bound}(n)/b^n + 2^{-k}$（两端同乘 $b^n$ 并结合 `pro_orbit_mod1_partial_sum`，零胶水直接满足 `C0_Shadowing.shadowed_orbit_implies_normal` 前提）：
   - **Stoneham $\alpha_{2,3}$**（`pro_stoneham_23`）：$b=2$，$r_n = 1/3^m$（当 $n+1 = 3^m, m\ge 1$）否则 $0$；零缠绕跟踪 $0 < x_n - y_n < 1/(n+1)$（$n\ge 3$）。
   - **BBP($\ln 2$)**（`pro_bbp_ln2`）：$b=2$，$r_n = 1/(n+1)$，目标 `UpReqLn2Irrational.ln2i_x`；**环面**跟踪 $d_{\mathbb{T}}(x_n, \{2^n \ln 2\}) \le 1/(n+1)$（注：欧氏距离在 $n=4$ 即因 wrap-around 失效！）。
   - **BBP($\pi$)**（`pro_bbp_pi`）：$b=16$，$r_n = P(n)$，目标 $\alpha_{\mathrm{eff}} = \pi/16$；由精确多项式恒等式 $\mathrm{Den}(P) - (n+1)^2 \mathrm{Num}(P) = 392m^4 + 2201m^3 + 4494m^2 + 3902m + 1185 > 0$（$n=m+1\ge 1$）得 $P(n) \le 1/(n+1)^2$，从而缩放尾项满足 $T_n \le \frac{1}{15(n+1)^2} < \frac{1}{4(n+1)}$（$n\ge 1$）且 $T_0 \le 63/320 < 1/4$；经 `C0_Shadowing` + 一步左移引理 `equidist_shift_left_1`（利用 $\{16^{n+1}(\pi/16)\} = \{16^n \pi\}$，偏差至多增 $1/N$）导出 `NormalModulus 16%N bbp_pi_qreal`。

2. **两层非玩具化障碍分离定理（彻底修复 B2 正阶漏洞与 B5 实质性升级）**：
   - **Layer 1（未放大尾质量 `UnamplifiedTailMassSpec` — 精确刻画 BBP($\ln 2$) 与 BBP($\pi$) 的本质分化）**：
     - Stoneham $\alpha_{2,3}$（总驱动和 $\sum_{k\ge 1} 3^{-k} = 1/2$）与 BBP($\pi$)（$P(n) = \frac{120n^2+151n+47}{(8n+1)(2n+1)(8n+5)(4n+3)} = \Theta(1/(n+1)^2)$，实测 $n\ge 1$ 尾和 $\approx 0.2522 < 1$）**均满足** `UnamplifiedTailMassSpec`；
     - BBP($\ln 2$) 凭借 **O2-a 调和倍增发散** $\sum_{n=M}^{2^K M - 1}\frac{1}{n+1} \ge \frac{K}{2}$，在 **Layer 1 即被直接证伪**（`bbp_ln2_fails_tail_mass`）。这也从正面揭示为何 BBP($\pi$) 的障碍绝不能仅靠未放大尾和发散刻画，而必须深入动力学倍增放大层。
   - **Layer 2 · 定理 O1 与 O1-bridge（广义近似静默窗口 + 正阶真原根周期覆盖 `ApproxZeroWindowPrimRootSpec`）**：
     - 强制纳入**正阶 `azw_ord_pos`（$\operatorname{ord}_k \ge 1$）**、**真乘法阶最小性**（$\forall 1 \le d < \operatorname{ord}_k,\; b^d \not\equiv 1 \pmod{q_k}$，彻底堵死退化 $\operatorname{ord}_k = 0$ 漏洞）、**大阶/约化剩余密度**（$q_k \le c \cdot \operatorname{ord}_k$）、**块正密度与满周期覆盖**（$\operatorname{ord}_k \le M_{k+1}-M_k$ 且 $M_k \le D(M_{k+1}-M_k)$），并放宽静默条件至**允许块内非零驱动、仅要求窗口动力学放大累计扰动 $\mathcal{A}(P, M_k, L_k) := \sum_{j=0}^{L_k-1} b^{L_k-1-j}|r_{M_k+j}| \le \theta$**（任意有限容限 $\theta > 0$）。
     - **结构桥梁定理 O1-bridge（`approx_zero_window_implies_block_shadow`）**：由 $\mathcal{A}(P, M_k, t)$ 对 $t$ 单调不减及环面三角不等式，机证满足 O1 即推出块内每步 $0 \le t \le L_k$ 满足 $d_{\mathbb{T}}(x_{M_k+t}, \{b^t a/q_k\}) \le \theta$，直接将 O1 与真周期 $\operatorname{ord}_k \ge q_k/c$ 的纯周期轨道相位锁定绑定。
     - **Stoneham 黄金正例**：对**任意小**容限 $\theta > 0$ 均成立 `stoneham_satisfies_O1`（取 $M_k=q_k=3^{k+1}, \operatorname{ord}_k=2\cdot 3^k, c=2, D=1, \mathcal{A}=0\le\theta$）。
   - **Layer 2 · 定理 O2 与 O3（必须消费 O2 放大爆破的 $\forall\theta>0$ vs $\neg\exists\theta>0$ 构造性分离）**：
     - 设任意 `ApproxZeroWindowPrimRootSpec P`，取整数 $T = \max(1, \lceil\theta\rceil)$、$R = D+1 \ge 2$。由 `azw_mod_unbounded` + `azw_ord_large` + `azw_ord_cover` 可取任意大的 $L_k = M_{k+1}-M_k-1$，且 `azw_block_dens` 强制 $M_k + 1 \le R(L_k+1)$。
     - **BBP($\pi$) 证伪（消费 O2-b `bbp_pi_amplified_blowup`）**：令 $B = \mathrm{bitlen}(5TR^2)$，取 $L_k \ge 4 + B$，纯初等拆解 $16^{L_k-1} = 2^{2(L_k-1)}\cdot 4^{L_k-1} > (5TR^2)\cdot (L_k+1)^2 \ge 5T(M_k+1)^2$（已由 Python 精确验算全真），调用 O2-b `bbp_pi_amplified_blowup` 直接得 $\mathcal{A}(\mathrm{pro\_bbp\_pi}, M_k, L_k) \ge 16^{L_k-1} P(M_k) \ge \frac{75}{64} T > T \ge \theta$，与 `azw_quiet_approx` 矛盾，导出 `bbp_pi_fails_O1 : ... -> Empty_set`！（同时保留 O2-b 首分量 $4/(8n+1)$ 调和倍增发散 $\ge K/4$ 作为通道分解旁证。）
     - **BBP($\ln 2$) 证伪（消费 O2-a `bbp_ln2_amplified_blowup`）**：令 $B = \mathrm{bitlen}(TR)$，取 $L_k \ge 4 + 2B$，初等拆解 $2^{L_k-1} = 2^B\cdot 2^{L_k-1-B} > (TR)(L_k+1) \ge T(M_k+1)$，调用 O2-a `bbp_ln2_amplified_blowup` 直接得 $\mathcal{A}(\mathrm{pro\_bbp\_ln2}, M_k, L_k) \ge \frac{2^{L_k-1}}{M_k+1} > T \ge \theta$，导出 `bbp_ln2_fails_O1 : ... -> Empty_set`！

---

## §4 零 `Obj.magic` 提取、双轨分离性能防线与验收门闸规格

本章严格对齐 `D:\ComplexAnalysis\ConstructiveWorld-Set\CONSTRAINTS.md`（v1.3，2026-12-01）全八节红线与 `ConstructiveWorld-Set` CI 门闸链。

### 4.1 门闸总链（CI 顺序，单棵 Live 树，全部 24 个新叶 Born-Clean 零容忍）

| 顺序 | 门闸 | 检查内容与红线标准 | 本项目针对性合规保障 |
|---:|---|---|---|
| 1 | **`gate1`** | 源码面毒药词扫描（零 `Admitted`/`admit`/`Axiom`/`Parameter`/`vm_cast_no_check`/`native_cast_no_check`/`Classical`/`Reals`） | 全项目 24 叶零公理、零实数标准库、零 `cast_no_check` |
| 2 | **`gate4`** | 注释卫生（五字段规范头 + 禁用词，exit 1 红 / exit 2 黄） | 每叶落盘严格配备标准五字段头部，不含占位词 |
| 3 | **`gate6`** | 静态 `Prop` 泄露普查（`ch1` 语句面 + `ch2` 字段位，对比 `gate6_baseline.json`，新增 = 红） | 全线 24 叶统一采用 `C0_SetOrderQ.BoolEq` 单态载体（**零 `Prop` 语句、零 `Prop` 字段、零 Set 构造子内嵌 `Prop`**），确保 `ch1/ch2/ch3 = 0/0/0`；`Prop` 仅允许在证明体内部短暂消费 `lia`/`lqa` |
| 4 | **Build Live** | 按 `order.txt` 拓扑增量编译（指纹 SKIP 信任缓存 + 热控包装 + `BUILD_MAX_FAILS=1` fail-fast） | 24 叶按 §1.1 DAG 顺序追加至 `order.txt` 尾部，**不改动现有 742 件基座**，避免缓存失配与重编译风暴 |
| 5 | **`gate7`** | 每模块单命令 `Separate Extraction` + `.ml`/`.mli` 双面 `Obj.magic` 统计 + 名称丢失差值（4a）＋ `ocamlc` 编译运行（4b） | 见 §4.2 零 `Obj.magic` 三防线与提取证据铁律 |
| 6 | **`gate5`** | `.vo`/`.vos`/`.vok` 二进制隔离检查 | 标准 CI 流程执行 |
| 7 | **`coqchk`** | `coqchk -bytecode-compiler yes -o` 全树共享闭包单趟核验 | 全部 24 叶经独立内核复核通过 |
| 8 | **`gate2`** | 公理哨兵（块状态机，banner 版本锁 `9.3.0`）+ `Print Assumptions` 全量 `Closed` | 无条件叶（C0、C1 $\sqrt{3}$、C2、C3 BBP 恒等式、C4 O1/O2/O3）全 `Closed`；条件定理前提显式放于 `Set` 函数箭头（Law 5 诚实接口，零隐式公理） |

### 4.2 零 `Obj.magic` 提取铁律与 E1/E2/E3 防线（`CONSTRAINTS.md §2.1 & §3`）

1. **封死全部三类 `Obj.magic` 违规家族**：
   - **禁 E1（依赖布尔大消除）**：严禁 `sigT (fun b : bool => match b with ... end)` 或索引 GADT 大消除（`arch_shared_cache.md:12` 已记录 `GaC2_17_StripVerticalAsm` 触发 `Obj.magic 2/0` 复发案）。二选一分支一律用具体代数和 `sum A B` 或单态代数和（如 `BBPRes`）。
   - **禁 E2（多态 Record 字段 `exact`）**：绝不建多态 Record，所有 Record 字段均经显式类型标注的具化 `Definition` 构造（避 `UpAblMetaWindow` 13 处违规复发）。
   - **禁 E3（泛型抽象类型参数实例化）**：全部可提取函数与 Record 固定在单态具体类型 `N`/`Z`/`Q`/`positive`/`Qi`/`BBPRes` 上，严禁出现抽象类型参数 `{A : Set}`（避 `LW3*` 家族 14 处违规复发）。
2. **工具链防呆（WF-B / WF-C）**：全部导出标识符纯 ASCII 命名、置于模块顶层（不包 `Module ... End`）、零保留字；若单模块导出名较多则按 `CONSTRAINTS.md §4.1` 分批调用防超时。
3. **落盘提取证据铁律（`CONSTRAINTS.md §3`）**：每叶落盘必须提交**一手真实 `Separate Extraction` 原命令输出** + `.ml`/`.mli` 双面 `grep Obj.magic` 计数（必须 `0/0`），绝不以 `exit 0` 或转述记录冒充证据。

### 4.3 双轨分离与性能防线（4d 预算与 `CONSTRAINTS.md §6`）

1. **计算核物理隔离**：`C3_BBPExtractorN.v` 零导入 `S01..S15`/`Q`/`Real`，`Separate Extraction` 仅拉取 `BinNat`/`BinPos`/`List`/`Bool`，彻底切断历史基座污染提取产物。
2. **零一元 `nat` 爆炸（全项目 6 处 `nat` 边界穷尽清单，严防逃逸）**：全线大数演算（进制幂 $b^N$、$16^n$、$3^K$、步数 $N$、游程上界 $L_{\max}$、门槛 $N_0$）及全部可提取运行入口一律采用二进制 `N`/`Z`/`positive`（彻底撤除无界 `*_nat` 提取包装）；全项目 24 叶中**所有**出现 `nat` 的位置穷尽锁定为以下 6 处受控边界（前 3 处有界计算/归纳，后 3 处隔离/受限）：
   - ① **Stoneham 级数阶 $K$**（浅层有界：$3^{20} > 3.4\times 10^9$）；
   - ② **C3 幂级数/多项式归纳阶 $N$**（纯符号证明，仅在 $N=8$ 做小深度数值求值）；
   - ③ **BBP 倍增循环燃料** `S (S (N.to_nat (N.log2 mm)))`（对数有界：$n=10^{18}$ 时仅 $\le 64$ 步）；
   - ④ **C1 历史桥 `C1_05.c1_from_piu_mu_criterion`**（**仅证明、禁运行**：因旧仓 `piu_mu_criterion.v:155` 分母为一元 `q : nat`，仅在证明字段 `c1_pow_lb` 内做符号级 `Z.to_nat q` 适配；运行时核 `c1_find_diff_digit_N` 与 `c1_next_diff_digit_N` 物理隔离，绝不在运行态或 `vm_compute` 中对大 `q` 求值 `c1_pow_lb`）；
   - ⑤ **C4 历史桥 `C4_02`**（入口以一行透明引理将 `UpReqLn2Irrational.v:127` 中一元 `Nat.pow` 转为 `Z.pow`，不渗入提取路径）；
   - ⑥ **C1 受限小下标推论 `c1_next_diff_digit_nat_small`**（类型面强制 `NatLeS N_pos 1000` 显式硬帽，且**严格排除**于大 $N$ 提取/运行路径之外；核心提取入口仅为纯二进制 `c1_find_diff_digit_N`、`c1_next_diff_digit_N`、`c1_next_period_break_N`）。
3. **OCaml 栈深与有理分母防呆**：
   - `C0_EquidistNormal` 提供尾递归 `count_lt_acc` 与规范 `N.peano_rect` 等价桥；
   - `C3_BBPExtractorN` 前段/尾段循环使用 `N.iter`（底层 `Pos.iter`，栈深 $O(\log n)$）；
   - `C1_04` 扫描器按 `positive` 二分递归（栈深 $O(\log L_{\max})$）；
   - `C2` 采用通分范式 $P_K/(3^K 2^{3^K})$、`C4` 计算轨 `pro_orbit_exec` 每步套 `Qred` 杜绝 `Qplus` 分母膨胀。
4. **`vm_compute` 单次 `let`-sharing 律（`CONSTRAINTS.md §6`）**：凡在证明中使用 `vm_compute` 核验常量表或多项式系数，重算子必须以 `let` 绑定一次再索引读出（禁止在 `map`/`fold`/`seq` 内重复求值）；所有 `*_spec` 纯转换等式桥体内禁用 `vm_compute.`。
5. **默认 `Defined.` 透明**：所有计算函数、模量构造子与主定理以 `Defined.` 结尾；仅内部纯 `Prop` 巨型算术引理允许 `Qed.` 隔离证明项内存。

### 4.4 独立 OCaml 提取端到端测试方案（4b / 4c 黄金自检向量）

采用**双通道隔离策略**（对齐先有艺总卷 §4.2 剪枝不卷 $10^9$ 位榜单）：
- **Track A（主认证通道，纳入 `gate7` 4a–4c，零 TCB 膨胀）**：原生 `Separate Extraction` 不做任何 `Extract Constant`/`Extract Inductive` 覆写，OCaml 直接运行二进制 `BinNat`/`BinPos`，配极薄 CLI 驱动核对下表黄金自检向量（4c 必须输出与合约逐项比对表，**`exit 0` 不算证据**）：

| 构件 | 提取入口函数 | 4b/4c 端到端黄金自检输入与预期输出合约 | 预期量级 |
|---|---|---|---|
| **C3** | `bbp_pi_hex_digit_N`<br>`bbp_pi_hex_window_N`<br>`bbp_pi_self_check` | ① `[0..23]` = `243f6a8885a308d313198a2e`；<br>② `[100..107]` = `29b7c97c`；<br>③ `[500..507]` = `86af7c72`；<br>④ `[1000..1007]` = `49f1c09b`；<br>⑤ 进位边界 `n=46`（切片 `d0082`）输出 `0xd`（13） | 原生 `BinPos`/`BinNat` 毫秒至百毫秒级（$n\le 10^3, W\approx 2^{40}$ 仅约 40 构造子） |
| **C1** | `c1_find_diff_digit_N`<br>`c1_next_diff_digit_N`<br>`c1_next_period_break_N` | 无条件 $\sqrt{3}$（$E=1,\tau=1,M=4$）在 $b\in\{2,10,16\}$、$N\in\{0,10,50,100\}$ 上吐出纯二进制 `N` 差异位 $k \in [1, L_{\max}+1]$ 并独立回验 `digit(N+k) <> edge` | 毫秒级（$O(\log L_{\max})$ 步，零 `nat` 分配） |
| **C2** | `stoneham_K0`<br>`stoneham_N0`<br>`stoneham_perturbed_orbit_N` | ① `stoneham_K0 1 (1#2) = 162`、`stoneham_K0 1 (1#10) = 3632`；<br>② `stoneham_N0 1 (1#10)` 精确输出 $3^{3632}$（5,756 bit）；<br>③ 轨道 $n=1..242$ 零进位与 $0 < x_n - y_n < 1/(n+1)$ 核验 | `K0` 微秒级，`N0` 毫秒级 |
| **C4** | `pro_orbit_exec` | ① BBP($\ln 2$) 在 $n=4, 15, 93, 94, 95$ 实测环面距离 $d_{\mathbb{T}} < 1/(n+1)$；<br>② BBP($\pi$) 在 $n=0..40$ 实测 $15(n+1)^2 d_{\mathbb{T}} \le 1$ | 毫秒级（每步 `Qred`） |

- **Track B（可选基准通道，显式隔离于 `gate7` 之外）**：若论文附注更大偏移抽样（如 $n \ge 10^5$），仅在独立 bench 驱动映射 `ExtrOcamlZBigInt`/`Zarith` 并显式声明 TCB 扩展。
- **本机工具链缺口与处置**：C3 席已实测本 Windows 机器 `which ocamlc ocamlopt ocamlfind` 仅检出 `/c/Rocq-Platform~9.1~2026.01/bin/ocamlfind`，`ocamlc`/`ocamlopt` 不在默认 PATH 中（`gate7_extract_run.py:20-21` 在缺工具链时会跳过 4b）。落地阶段须在派单环境显式配置 Rocq Platform / opam switch 的 `ocamlc`/`ocamlopt` 绝对路径，或在具备完整 OCaml 工具链的 macOS/CI 节点执行 4b/4c 实编实跑并回填验收单。

---

## §5 分期施工波排程建议（Phase A / B / C）与诚实边界声明

### 5.1 三期分波施工路线图（严格按 DAG 拓扑与可并行度排程）

| 施工波 | 覆盖构件与模块 | 前置依赖 | 并行拓扑 | 预估规模与工时 | 阶段独立可交付成果与退出门闸 |
|---|---|---|---|---|---|
| **Phase A**<br>底座脊柱 ＋ 左翼旗舰波 | **C0**（4 叶：`C0_SetOrderQ`, `C0_DigitStream`, `C0_EquidistNormal`, `C0_Shadowing`）<br>＋ **C1**（5 叶：`C1_01..05`） | 零新依赖；仅只读消费现有 `piu_mu_criterion`、`UpReqSqrt3Irrational`、`piu_zz_constants` | 先落 `C0_SetOrderQ`（根叶）$\to$ `C0_DigitStream..Shadowing` 与 `C1_01..02` 并行 $\to$ `C1_03..05` | **9 叶 / ~1,900 行**<br>预计 2–3 个施工轮次 | ① C0 零 LPO 无符号数字流 + 定量环面 shadowing 主定理全绿；<br>② C1 无条件 $\sqrt{3}$ 旗舰见证通过 `gate6` 0/0/0 + `gate7` 4a/4b/4c（零 `Obj.magic` 实跑输出下一不同位）；<br>③ $\pi$ 十六进制进位燃料与双轨道参数面就绪，解除 Phase B2 阻塞 |
| **Phase B**<br>双翼核心闭合波（两条独立通道全速并行） | **Lane B1 · C2**（4 叶：`Stoneham_01..04`）<br>＋ **Lane B2 · C3**（6 叶：`C3_QiRing`, `C3_QiExpLog`, `C3_BBPIdentity`, `C3_BBPExtractorN`, `C3_BBPCorrectness`, `C3_BBPExtract`） | Phase A 完成（`C0` 与 `C1_03`/`C1_05` 绿灯）；`C3_BBPExtractorN` 零前置可与 Phase A 同步提前开工 | **Lane B1 与 Lane B2 100% 物理无依赖，可双线并行**；Lane B2 内 `C3_BBPExtractorN` 与 `C3_QiRing..BBPIdentity` 亦可双线并行 | **10 叶 / ~3,090 行**<br>*(B1: 1,260 行；B2: 1,830 行)*<br>并行工时 3–4 个施工轮次 | ① **B1 里程碑**：Stoneham $\alpha_{2,3}$ 无条件显式定量 `NormalModulus 2%N` 全绿 `Closed`，OCaml 实跑 `stoneham_K0`/`stoneham_N0`；<br>② **B2 里程碑**：纯 $\mathbb{Q}[i]$ 零积分 BBP = `real_pi_geom` 全绿 + 零 `Obj.magic` 独立 OCaml 抽取器 4b/4c 逐位命中 `[0..23]`、`[100..107]`、`[500..507]`、`[1000..1007]` 与 `n=46` |
| **Phase C**<br>皇冠明珠整合波 ＋ 全树认证 | **C4**（4 叶：`C4_01..04`）<br>＋ **C2 桥叶**（1 叶：`Stoneham_05_PerturbedOrbitBridge`） | Phase A + Phase B 全部绿灯；只读消费 `UpReqLn2Irrational` | `C4_01` 先落 $\to$ `C4_02`、`C4_03`、`Stoneham_05` 三叶并行 $\to$ `C4_04` 收口 $\to$ 全仓 `coqchk` & CI 总认证 | **5 叶 / ~1,000 行**<br>预计 1–2 个施工轮次 | ① 全证明助手生态首例 Bailey–Crandall 条件正规性定理（$\ln 2$ & $\pi$）全绿；<br>② 同一 `PerturbedRadixOrbit` 接口下机证 O1（Stoneham 成功）/ O2（BBP 发散与放大爆破）/ O3（`-> Empty_set` 证伪）；<br>③ 24 叶全量并入 `order.txt`，通过 `gate1/4/6/7/5` + `coqchk -bytecode-compiler yes -o` + `gate2`（9.3.0）整套认证，进入论文撰写管线 |

### 5.2 诚实边界与未执行核验声明

1. **本阶段零编译、零改码声明**：
   - 本《总架构规格书 v1.0》编制全程**未运行 `coqc`、`coqchk`、`Separate Extraction`、`ocamlc` 或 `gate1..gate7` 脚本，未修改任何现有仓库文件**；
   - 文中 16 项校验（`V-C0-1..V-C4-3`）的「已销账」指**数学推导、Python `Fraction`/高精度算术确定性验证及现有源码只读核对**闭合，**不代表 Rocq 9.3.0 机器编译已通过**；所有 24 叶的最终认证状态均以 Phase A/B/C 实际落盘后的真实 CI 门闸与 `coqchk` 原输出为准。
2. **上游条件前提与同步前置项如实披露（Law 5 诚实接口）**：
   - **无条件全闭环资产**：`C0` 全部 4 叶、`C1` 通用定理与 $\sqrt{3}$ 实例（`UpReqSqrt3Irrational`）、`C2` Stoneham $\alpha_{2,3}$ 全部 5 叶、`C3` 纯 $\mathbb{Q}[i]$ BBP 恒等式与全定义抽取器骨架、`C4` 抽象定理与 O1/O2/O3 障碍分离定理均为**零全局假设、零外部前提**。
   - **上游依赖与条件透传项**（须在定理接口显式保留，绝不隐瞒）：
     - `C1` / `C3` 对 $\pi$ 的无条件实例化与历史 `piu_mu_criterion` 隔离边界：实查 `ConstructiveWorld-Set/ConstructiveWorld_Live/piu_mu_criterion.v:39-58,154-173` 证实两处历史限制：① 其 `dval (Z.of_nat q) (-p)` 与 `ConstructiveWorld-Main` 参数倒置，且 `Main/piu1932_uncond_zz.v:62-86` 尚对六前提链有条件；② `piu_mu_MuBound` 分母为一元 `q : nat` 且使用内嵌 `Prop` 构造子的历史冻存载体 `piu_mu_QleT`。施工波严禁擅自改动 `Set` 仓基座；`C1_01..04` 与 `C3_BBPExtractorN` 彻底零依赖 `piu_mu_criterion`；历史消费桥 `c1_from_piu_mu_criterion` 仅隔离于 `C1_05`（语句面零裸 `Prop`、仅作符号证明桥、绝不于运行态对大 `q` 求值 `Z.to_nat`）。若后续决定在 `Set` 仓直接实例化 `piu1932_uncond_zz`，须另立专项微修 PR 附 `CONSTRAINTS.md §1.6` 签名迁移账本；在此之前，`C1_05` 与 `C3_BBPCorrectness` 以显式严格 `real_lt` `PiNon16AdicGuard` / `C1_DiophantinePowerBound` 参数面交付（一旦上游闭合即零改动升格为无条件）。
     - `C4_02` 对 `UpReqLn2Irrational.v:25-26` 之消费：`UpReqLn2Irrational` 显式以 `ln2i_escape_spec` 为前提；`bc_ln2_conditional_normality` 在其 `NonBadicWitness 2%N` 接口处如实透传，不伪造无条件声明。
     - `G-P0-1` 提及之 `metasecdev/math-proofs` `MahlerSharpAllQ7.lean` 仅做了静态源码核验（未本地运行 Lean 4 编译复查其传递依赖）。
     - `4b/4c` OCaml 实编实跑：因当前 Windows 机器默认 PATH 缺失 `ocamlc`/`ocamlopt`，须在施工波启动前补齐工具链路径或绑定 macOS CI 节点执行，严禁跳过 4b/4c 宣称完工。
3. **不碰现有主仓与基座红线**：Phase A / B / C 全部 24 个 `.v` 文件严格以独立叶模块增量落盘；严禁修改 `ConstructiveWorld-Set` 现有 742 件基座（含 `S01..S15`、`mach_*`、`LW3*`、`UpReq*`），严禁触碰无关主仓文件。
