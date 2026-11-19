# CI 运维白皮书 · 通用层（全仓共用·单源正本·20261117）

> **适用域**：ConstructiveWorld 生态全部代码仓（Main／Set／rocqwash／rocq-pi-leibniz 及后续仓）。
> **单源声明**：本文件为 CI 运维通用原则与约束的唯一措辞源——各仓数据文档（ci-ops-data.json 等）引用本文件原则·禁各处改写。修订只改本文件。
> **依据**：近期 CI 修复实战蒸馏（20261114-17·SL/P7/y-carrier/vo-gap/attest 重铸/runner 管理/桥劫持/NETRED 等全波次）。
> **修订**：20261120 v1.4——新增 §10 认证并行化可移植性边界（K-lane 轮转分片禁用·admit 边界异常双实证）＋§11 gate7 per-module 帽的名字数分档盲区（LW3FamScale 判例·显式 --timeout 正形）＋§12 摘除三步正形（源件+注册面+镜像·注册面行残留=覆盖断言红判例）＋§13 watch 驱动本机直调（NETRED 免疫·checkout 型三连死判例）＋§14 自愈边界铁令落卷（非瞬态红 rerun 无效分类）。
> 20261119 v1.3——新增 §8 coqchk 字节码旗定律（vm_compute 咬合证明的内核复核必修旗·双机双实证·有界组验正形）；§1 第三捷径（字节码旗）适用面自 build 正式扩展到 coqchk 复核面。
> 20261118 v1.2——§1 重写为正典形态（run#94 参照炉·种子链闭环·PBLD_AUTO_BASE 正形）＋档案保护条款；§2 三新故障模式对齐（skip-regression 三分类）；用户令「#94 最快三捷径规范入册·与不一致处对齐」。v1.1 原表述（mtime fingerprint 为 Build 捷径主形）经 run#107 实证勘误：mtime -nt 在 checkout 落盘序下不可靠·生成失效模式（AUTO_BASE）才是正形。

---

## §1 三捷径体系（全仓通用·正典形态＝run#94）

已认证模块通过三条捷径跳过重复验证。**正典参照炉＝Main CI run#94（head 32f0ea6·20261116）**：全炉 **19 分钟**——seed 播种 1049 .vo → **Build 步 97 秒（skip=1050·compiled=0）** → coqchk 继承 1049 只真验 1 件 → 收炉。任何偏离此形态（Build 大面积 [L*] OK 行、coqchk sent 数暴涨）＝捷径回潮，按 §2 skip-regression 处置。

| 捷径 | 机制 | 配置位 | 正典判定行（炉日志） |
|---|---|---|---|
| **①种子播种** | 炉前从本地信任缓存整树播种（furnace93_seed manifest 按源 sha 过滤＋main93 沙箱 BUILD_DONE 闸整层拷贝） | coq93.yml Seed 步＋`rocq93_work_20261101/furnace93_seed/`＋`main93/ConstructiveWorld_vo/_93m_BUILD_DONE` | `FURNACE93-SEED: manifest=N seeded_valid=M`＋`seeded (mirror-deleted stale) K .vo`（K 应≈全树） |
| **②Build 生成失效跳过** | **PBLD_AUTO_BASE=1（job env 必设）**：以最近绿炉 head 为 base→diff changed 集→反向依赖闭包失效→**其余全量 SKIP**；mtime 兜底仅作 base 判定失败的降级（其 `-nt` 判据在 checkout 落盘序下不可靠·勿依赖） | coq93.yml job env `PBLD_AUTO_BASE: "1"`＋parallel_build.sh | `parallel_build: layers=L total=T compiled_or_invalidated=X skip=Y fail=0`——**Y 应≈T**（X=本波真变更件数） |
| **③coqchk 档案继承** | .vo sha256＝档案在册值 → coqchk 免列；vm_compute 证书 `-bytecode-compiler yes` | cw_attest.json（唯一合法写手＝attest_cast.py）＋parallel_chk.sh | `PCHK-ATTEST-SKIP: inherited=N sent_to_chk=M`——M 应=本波新验件数 |

**种子链闭环（三捷径的生命线·20261118 补齐）**：新模块 → 冷编取得认证（首验·设计行为）→ **炉绿后「Recycle new-module .vo into the seed chain」步自动回流**（furnace93_seed 补拷＋manifest 追加 v_sha256/vo_sha256 契约＋main93 沙箱回灌）→ 下一炉种子播种覆盖它 → 走捷径。**此环缺失＝永久首编循环**（run#107 实证：wave-2 件首编后不回流·每炉重新冷编）。

**档案保护（跳过捷径回潮事故条款·run#105 波）**：

- `cw_attest.json` ＝**认证层账本**（§6 认证层同款待遇）——**零自动触达**：autofix／机械化扫荡／任何整文件重写类工具一律排除在触达面外；唯一合法写手＝`attest_cast.py` 重铸器（绿炉产物）。
- **回潮检测一刀**：commit 后对关键账本（档案/manifest/白皮书）做计数断言＋tree_sha/hash 对表（stale-base assembled commit 静默抹杀检测器——本族病两次实锤）。
- **新件首编豁免**：新件每炉首编＝设计行为（首验取得认证），**第二炉起必须跳**——跳不回去即查种子回流步与档案（先查 SEED-RECYCLE 行·再查 manifest 条目·最后查档案）。

## §2 故障模式分类学（跨仓通用）

| 模式 | 症状 | 根因 | 修法 |
|---|---|---|---|
| checkout-red | `not our ref` / `couldn't find remote ref` | 镜像缺新 commit（API 铸后或他席推后镜像未同步） | 绕桥 fetch + update-ref + rerun |
| furnace-hang | coqc 0 CPU / 8MB 工作集 | **非挂**——rocqworker 子进程满负荷（巨常量单核重算） | 照常磨·采样须测 worker 子进程 |
| gate-false-positive | YAML schema 红 / 主炉不接单 | 注释续行顶格断 mapping | 修 YAML 缩进 |
| attest-stale | PBLD-COV-NO-VO（新件编译产物缺席） | 新模块无档案条目 | attest_cast 重铸＋种子回流步（SEED-RECYCLE） |
| vo-gap | Live-only 落岸 → vo 树缺源 | 双树不同步 | 补 vo 树源 + 册行 |
| runner-offline | API /actions/runners = offline | Listener 进程灭 | 双席重启（.env 钩变量须验） |
| yaml-syntax | schema 红 / jobs=0 | 注释续行顶格断 mapping | 修缩进 |
| w3-trigger | 大量 skip 失效 | W3 兜底周期触发 | 调周期（20→500）＋重类豁免 |
| netred-window | Connection reset / 超时 | hosts 钉过时 | 分面探活 + 重钉 |
| push-anomaly | non-commit object / needs force | API 铸对象本地不在 | PATCH ref 替代 push |
| merge-conflict | read-tree 基底错 → 静默回退 | parent/base 写错 | 重贴修复 blob |
| autofix-leg | autofix 修复带伤未落岸 | 宿主分支 checkout 失败 | 修 checkout 前置 |
| skip-regression（回潮） | 老认证件每炉冷编／Build 大面积 [L*] OK／PBLD-GEN 无基底＋mtime 失效 | 三类：①档案被整文件重写回退②PBLD_AUTO_BASE 未设③种子链断环（新件不回流） | ①恢复档案 blob＋工具排除清单＋计数断言②job env 补 AUTO_BASE=1③核 SEED-RECYCLE 行与 manifest |
| runner-crash-netred | job 无红步即 fail／后继步全 None | Listener .NET SocketException 995（NETRED 阵发必死·事件日志 0xe0434352 铁证） | 复活配方＋看门狗／Listener 升级 |
| serial-rerun | 复跑炉把在飞炉取消 | rerun＝新 run 实例·同触发并发级联 | **在跑炉落定再发下一个**（或排队治理器接管） |

## §3 Runner 管理

| 项 | 规则 |
|---|---|
| 双席架构 | clean 席（主认证·有钩）＋旧席（并存·须补钩对称） |
| 钩接线 | .env `ACTIONS_RUNNER_HOOK_JOB_STARTED` ＝钩脚本绝对路径 |
| 复活配方 | Start-Process Runner.Listener.exe run（WorkingDirectory 设 runner 根）→ API online/busy 复核 |
| 判据 | 「观察 ci 没拉起」九成 = runner offline（API /actions/runners status + WMI 进程探测两刀定位） |
| 重启生效 | .env 变更须 listener 重启才加载 |
| 挂死判据 | coqc **worker 子进程** 0 CPU + 8MB 工作集双采样 = 真 hang（包装壳 0 CPU 无意义） |
| NETRED 崩溃自灭 | Listener .NET 未处理异常（SocketException 995 网络中止路径）＝**NETRED 阵发必死**·事件日志 0xe0434352 铁证 | 治＝看门狗自动重启／Listener 升级；判据配方见事件日志过滤（Application Id=1026 + Runner 字样） |
| 机器睡眠杀炉 | 整机睡眠＝全进程冻结（无事件无日志）→炉租约到期判 failure·log BlobNotFound——**第三种 infra 红**（与 crash/NETRED 并列）；判别=双日志硬断＋事件窗零＋排队 watch 无人领；治=长炉夜 AC 禁眠/看门狗 |

## §4 桥与镜像

| 项 | 规则 |
|---|---|
| 桥劫持 | 系统级 insteadOf github.com → 本地镜像——checkout/fetch 全落镜像 |
| PR 炉 | 镜像须有 refs/pull/N/head——job_started 钩自动同步 |
| push 炉 | 镜像须有最新 main commit——钩 fetch main + ff |
| API 铸 commit | 对象只在云端——镜像必落后 → PATCH ref 后须绕桥 fetch 同步 |
| 绕桥配方 | GIT_CONFIG_GLOBAL=空文件 + GIT_CONFIG_NOSYSTEM=1 + 真 GitHub URL |
| 认证回灌 | 绿炉 vo 树 → main93 沙箱整树拷贝（.v+.vo+册+BUILD_DONE） |

## §5 推岸规程

| 方式 | 适用 | 命令形 |
|---|---|---|
| git push | 本地有对象·NETRED 窗外 | 绕桥 + extraheader auth |
| API PATCH ref | API 铸 commit（对象在云端）| PATCH refs/heads/main {"sha": ...} |
| API git-data 全链 | 需逐 blob 断言时 | blob POST → tree POST → commit POST → ref PATCH |
| 禁 | 直推 main（工作流中）·零断言 push | — |

**NETRED 切面**：git 面（github.com:443）与 API 面（api.github.com）健康独立——一面断切另一面·分面探活（curl --resolve 逐 IP）。API 铸 commit 的 author/committer 字段带尾部换行＝422 Unprocessable（subprocess 输出须 strip）；DNS 阵发期 getaddrinfo 失败＝curl --resolve 钉 IP 绕过。

## §6 层律（全仓通用·宪法级）

| 层 | 内容 | 权限 |
|---|---|---|
| 数据层 | taxonomy 行/词表/改写表 | 乙档自动（新类首准人工一次） |
| 代码层 | tools/ 代码面 | gated 人批 |
| 认证层 | 判定语义/语句体 | 零自动触达 |
| 宪法层 | 本白皮书＋五律 | 人类专属 |

## §7 rocqwash 对接面

| 对接件 | 消费什么 | 来源仓 |
|---|---|---|
| ci_triage 分诊表 | 故障模式分类→修复处方 | Main 仓 ci-ops-data.json |
| cw_sentinel | CI 状态监控→heal 触发 | Main 仓 coq93.yml 步链 |
| automerge 门 | PR 可合并性判定→自动合并 | Main 仓 PR 面 |
| symbiosis 喂送 | 跨仓经验条目→缺口账 | Main 仓 exp-ledger |

## §8 coqchk 字节码旗定律（vm_compute 咬合证明的内核复核·20261119 v1.3 新增）

**定律**：凡证明体含 `vm_compute` 咬合的 `.vo`，`coqchk` 内核复核必须带 **`-bytecode-compiler yes`** 旗。缺旗时内核走惰性转换路径，在单个大常量上磨（100% 单核·日志冻结·单常量名长时间不动）——这是**缺旗**，不是证明缺陷；处置＝插旗重跑，**禁止 kill 绕过、禁止降级标准、禁止改用弱判据顶替 coqchk 判决**。

| 面 | 要点 |
|---|---|
| 判别签名 | coqchk 进程 100% 单核＋输出日志冻结＋卡在**单个**常量名＝缺旗特征（多常量推进中的慢＝正常·vm_compute 大证明本来要算） |
| 实证一（焊接席·20261119） | 链改造组验：`-admit` 有界形式到达 build_n18 后在 `pb4cwin_remcertA_n18_i1` 单常量磨 8+ 分钟无判决·停手留痕 |
| 实证二（落地刀·20261118/19） | 全闭包复核 25 min 帽超时；`-norec` 形式仍慢（zz3_* 内部重进）；**插旗后 scoped 门正常出判决** |
| 正形（大闭包不全验时） | `coqchk -bytecode-compiler yes -silent -admit <上游库…> <目标模块…>`——`-admit` 只装载不重验上游；`-norec` 会连目标件自身常量一起全量重进（比 -admit 更慢·弃用） |
| 第三捷径扩展 | §1 第三捷径（字节码旗）适用面自 build 正式扩展到 **coqchk 复核面**——build 与 check 两面同一旗；炉端 chk 步已带旗（run#94 正典），**席端/验收刀端手工 coqchk 是缺旗事故高发面** |
| 红线不损 | coqchk 判决仍是落岸唯一金标准（认证铁律不变）；本定律只是让判决**算得出来**。缺旗慢≠可用弱判据（PA Closed／编译 rc）顶替判决——PA 与单进程多模块 Require 是必要证据面，判决仍归 coqchk |


## §9 落地刀正典（外发件落树推岸全工序·20261119 v1.3 新增·B1 波三→A转C落全案蒸馏）

外发包交付件落树上岸的唯一正典工序。十步有序·闸闸断言·任何一步不过即停手不落。

| 步 | 工序 | 正典要点 |
|---|---|---|
| 1 | 包验收 | MANIFEST md5 逐条机检（判例 46/46）＋回执/回传面全读＋复核席独立复跑账对读——包面先信机检再信叙述 |
| 2 | 验证树搭台 | clone 外稳定 temp 树（湿工作面禁用——多席 git 清扫会蒸发未跟踪件）；上游 .vo 借用＝**炉点同 HEAD 检出区整库借用**（直系九件不够——.vo 载入要求传递闭包全家桶在场；-Q 指检出区 vo 目录只读借） |
| 3 | 编译闸 | cpu_guard 包裹（G3 档放行形 `-AllowG3 -GearForce 0 -TempLimit 98`·条37 禁候窗）；逐件 rc＋耗时侧写落盘（无侧写=未跑） |
| 4 | 认证刀 | coqchk **必带 `-bytecode-compiler yes`**（§8 定律）；大闭包用 `-admit` 有界形；coqchk 拒 `-Q` 空根名→路径走 `ROCQPATH/COQPATH` 环境变量经 bash 闸脚本注入（world.run 无 env 参数） |
| 5 | 注册面三件套 | order.txt/_CoqProject 追加＋UpReqIndex 整批原子手术（新 ng_ 定义＋cons 链尾扩环＋统计字面值同步三改·对账引理编译期闭合＝机器自验）；**两树同款逐字节同**；UpReqIndex 独立编译 rc=0 脚本级复验（不信席口头） |
| 6 | 静态门闸 | gate1 毒词／gate4 头注五字段＋**注释面禁 R 号**（20261119 判例：R231 入注=双树硬红·修法=R 号外置 order.txt）／语句面普查与回执对表——推前本地全跑（`--file` 单件快验 rc=0 再推） |
| 7 | 落树纪律 | 白名单逐文件 add＋**staged 数量硬断言**（他席脏面/未跟踪件零沾）；commit 消息携带单号·摘牌/理由·换装恢复条件 |
| 8 | 推岸 | NETRED 阵发=重试环（25s×N·失败轮转）；**cred-embedded URL**（`https://user:token@github.com/...`）绕 insteadOf 桥（全局 ghproxy 只读代理会改写裸 github URL 且不认 git 推送·还会假答 ls-remote——真值以 API branches 端点为准）；探活推活合一循环＋push 后 API 双验 |
| 8.5 | **喂镜像（对象级）** | 绕镜像直推 origin（cred-embedded URL）后**必须对象级喂本地镜像**（`git fetch <对齐克隆> main:main` 于镜像仓）——否则炉 checkout 沿桥取件必 `not our ref`（6d55f12 四连红判例）；镜内无件=推岸未完成 |
| 9 | 落岸后盯守 | 三查＝新炉确认（head sha 对表）＋**防旧炉重跑守卫**（旧 head 排队 watch 一律 cancel·用户禁磨令优先于在飞神圣）＋runner listener 死活链（炉排队无人领=listener 死·`Start-Process bin/Runner.Listener.exe run` 复活即接单·JobStarted 钩自证） |
| 10 | 指数禁磨律 | **parallel_build 扫 vo 目录（find *.v）不扫注册面**——删注册行挡不住磨（判例 cbd74a6 前夜：b2_seg 摘牌后仍被编）；防指数磨必须**文件摘除**（git rm·簇闭包先 python 全树反查零外部消费者·历史永存·换装时点统一回植）；git 前置闸=当前炉 cancel（用户禁磨令覆盖在飞神圣）＋本地 compile 进程全清 |

**判例源**：B1 波三包（46/46）→ A转C落落地刀（四关全绿→NETRED 窗口推岸→PR#19 修复支→gate4 硬红→build 扫面真相→簇摘除 cbd74a6）全链。工艺细则判例（world.run 全路径／coqchk COQPATH／孤儿竞日志／睡眠杀炉）归经验卡族，本节只立工序正典。

## §10 认证并行化可移植性边界（20261120 v1.4 新增·Set 仓判例）

**定律**：Main 级 parallel_chk 的并行模式**不可按轮转分片简化移植**——K-lane 各道 `admit` 全部非本道模块的分片法，对**种子代际混合的检出树**会触发 admit 边界异常（`missing dep when computing closure`）：被 admit 的陈旧代 `.vo` 在闭包计算时暴露缺依赖。

| 面 | 要点 |
|---|---|
| 实证 | Set 仓 K-lane 首试：14 道×admit 互认→2.9min 红于 `missing dep (zzm2_qpoly)`（种子 vo 代际混合·build 全 skip 561 未暴露的陈旧依赖对）——同树**串行单趟同件绿**（串行无 admit·按依赖序装载闭包一致） |
| 正形（移植三件套·缺一即禁） | ①cost 表+packing（cost-weighted 分区非轮转）②skip-file 分区（attest 档案 hit 件才可 admit·T2 级联先行保依赖一致）③admit 只对**已认证字节**（档案 digest 对上）——三件套=Main parallel_chk 全量移植·轮转/简化/半搬皆禁 |
| 自愈边界 | admit 边界异常=**非瞬态**（rerun 同树同件必复现）→ 不属自愈 rerun 类·需人修（清种子代际或全量重编） |

## §11 gate7 per-module 帽的名字数分档盲区（20261120 v1.4 新增·Set 仓判例）

**定律**：gate7 per-module 提取帽的**名字数分档与提取重量不相关**——低名数重模块（如 38 名的 LW3FamScale·每名重咬合计算）落小帽档被杀，而名数分档修正案（WF-C）的动机案例恰是它自己——分档启发式自盲。

| 面 | 要点 |
|---|---|
| 实证 | Set 仓 240s 帽杀 LW3FamScale/LW3JointFill（38/43 名）→ 提 600s 仍杀 → 本地 1500s 双 trial 确认**提取发散不终止**＝件坏非帽紧 |
| 判别 | 帽杀≠帽紧的判别=**本地长帽 trial**（1500s·静默机·双 trial）：跑完出 magic=慢（抬帽）·不终止=发散（件坏·摘除+持票回铸席） |
| 正形 | yml 显式 `--timeout`（脚本 docstring verbatim 尊重）·值取「最重件实测×2 安全系数」；分档启发式（名字数）禁再作帽依据 |
| 供票纪律 | 提取发散件=红线律 IV（4a 可提取）违例——摘除+供票回铸席（extraction-safe re-cast）·**禁以帽豁免顶替提取认证** |

## §12 摘除三步正形（20261120 v1.4 新增·Set 仓判例）

**定律**：模块摘除（park/退役）的完整步=**三步缺一不可**：①`git rm` 源件（含双树镜像）②**同批摘注册面行**（order.txt/_CoqProject——残留注册行触发 build 覆盖断言红：注册行无源件=fail-loud 设计）③喂镜像（对象级）。

| 面 | 要点 |
|---|---|
| 实证 | Set 仓 287c1d3 只做①→Build ③a 覆盖断言红双平台（order 2 行+_CoqProject 2 行残留）→ 69db5bf 补②绿 |
| 铁律联动 | 注册面=构建面=认证面一致律（7b）：不一致时修复方向裁断前必查三源（本卷 7b-注册面一致律同源） |
| 摘除前置 | 消费位普查（python 全树 Require 反查·零外消费才可摘）＋当前炉 cancel＋本地编译进程全清＋摘除后注册面行数断言 |

## §13 watch 驱动本机直调（20261120 v1.4 新增·Set 仓判例）

**定律**：self-hosted watch 工作流的 driver 脚本调用**走本机对齐克隆的文件路径**（零网络）——checkout 型 driver 获取在 NETRED 环境必死（三连 443 实证·watch 腿自亡=分诊真空）。

| 面 | 要点 |
|---|---|
| 正形 | runner 与开发克隆同机共享：driver 直接 `python "<本地克隆>/.github/scripts/<driver>.py"`——克隆由桌侧对齐律保持与 origin/main 同步 |
| 前提 | 本地克隆 HEAD 对齐（桌侧对齐律）＋driver 在库（随仓提交）——对齐失步=watch 用旧 driver（可接受·downgrade 一轮） |
| NETRED 免疫 | watch 自身零网络（驱动文件本地读）·driver 内部的 API 调用走 API 面（与 git 面独立）——watch 腿存活率 ↑ |

## §14 自愈边界铁令（20261120 v1.4 新增·用户令 CI 修复铁令同轮落卷）

**定律**：自愈（rerun/heal）只对**瞬态类红**有效；**非瞬态红 rerun 无效**——每次 CI 修复必须先行分类，分类错误的 rerun=烧炉。

| 类 | 判别 | 自愈 |
|---|---|---|
| 瞬态类 | NETRED 阵发／runner 死亡已复活／资源竞态 | rerun-failed 有效（heal 腿） |
| 确定性内容类 | 提取发散／证明崩／引用缺失／分档盲区（同树同件 rerun 必复现） | rerun 无效——人修（内容/脚本/帽参数） |
| 注册不一致类 | 覆盖断言红／banner 缺失连带 | rerun 无效——人修（注册面操作案） |
| 自愈真空类 | **watch 腿自身死亡**（NETRED 杀 checkout/驱动）＝分诊真空——红而无人知 | watch 腿本机直调化（§13）＋哨兵双通道 |
| 铁令 | 每次修 CI 必附「自愈为何没修上」分析＋经验/数据修订进本白皮书（类节＋分诊表行＋exp 卡同轮）——**本节即 20261119-20 Set 采纳案四红的铁令履行卷** |
