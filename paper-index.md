# Coulomb R12 论文与 Lean 对照

按原稿的编号和页码排列。每条记录给出量词、结论和主要证明入口。[Release 2](https://github.com/d3c9dent/coulomb-r3-lean-/releases/tag/v2.0.0) 的验收包内附离线检索页面和完整类型。下方另列 [33 组正文结论和比较](#supplement)。

原稿为 Coulomb_R12.tex，共 7,823 行。原稿和 PDF 的校验值见[索引文件](audit/manuscript.json)。行号从 1 开始。

“直证”表示 R12 中有相应的定理或一组配合使用的定理。“沿用”表示主要结果在 R3 中已成立，条目也列出为 R12 补充的接口。“释义”对应备注 3 的数学内容。这里按结论查找，与主定理是否实际调用该条证明分开记录。

| 范围 | 陈述数 | 首条陈述页码 |
|---|---:|---:|
| [引言](#sec-0) | 4 | 4 |
| [第 1 节　经典流与回返体积](#sec-1) | 3 | 16 |
| [第 2 节　从粒子群到轨迹误差](#sec-2) | 7 | 23 |
| [第 3 节　固定端点之间的飞行和路径](#sec-3) | 5 | 36 |
| [第 4 节　物理遭遇和停止测试](#sec-4) | 6 | 47 |
| [第 5 节　路径、打包与树上比较](#sec-5) | 3 | 61 |
| [第 6 节　图权、秩和森林选择](#sec-6) | 10 | 77 |
| [第 7 节　传递估计与测量坐标](#sec-7) | 8 | 97 |
| [第 8 节　树积分与初次出现](#sec-8) | 9 | 115 |
| [第 9 节　指定图的发射和配对测试](#sec-9) | 3 | 138 |
| [第 10 节　循环积分与重复遭遇](#sec-10) | 11 | 147 |
| [第 11 节　两个独立圈的图](#sec-11) | 6 | 171 |
| [第 12 节　粒子系统的收敛](#sec-12) | 3 | 182 |

<a id="sec-0"></a>

## 引言

### 定理 A　加权回返下的平均场极限

第 4 页 · TeX 第 147–193 行 · `thm:main` · 直证

全局运动先于 T 和权重。任意 T≥0、该初值的经典解和一对与 N 无关的权重满足 M、E、W。先给 ε∈(0,1/12)，再给 d、c、C，最后遍历 N、k。 同一事件控制逐标签先取上确界的均方误差 N^(−1+ε)、W₂ 双边 N^(−1/6)、速度、间距和两项能量误差。另有 1≤p<3 的无条件 Lᵖ 极限、1≤k≤N 的边缘全变差和固定 k 的路径收敛及独立性。

主要证明见 [CoulombR12.paper\_statement](CoulombR12/Manuscript.lean#L24)、[CoulombR12.Statement.conditions\_iff](CoulombR12/Statement/Equivalence.lean#L26)、[CoulombR12.Rates.normalizedWeighted](CoulombR12/Convergence/Full.lean#L37)。

### 备注 1　方向判据及其闭端点

第 5 页 · TeX 第 206–237 行 · `rem:D-endpoint` · 直证

对给定解在全空间取方向下确界，H¹₀ 中取所有非零测试。区分 c_S>0 与 c_S≥0，端点估计对两种时间顺序和任意 d>0。 严格正时速度块单射，推出 S、T。非负时最小奇异值 ≥c_dΔ，最大奇异值在有界相域上一致有下界，非全长正时差的速度映射为双射。体积平均 ≤C p³(1+|log p|)，得单位权重与主结论。

主要证明见 [CoulombR12.GeometricCriteria.remark\_D](CoulombR12/GeometricCriteria/Directional.lean#L37)、[CoulombR12.DirichletDetails.constant\_eq](CoulombR12/DirichletDetails/Quotient.lean#L63)。

### 备注 2　支撑上的秩条件和弹性回返

第 6 页 · TeX 第 239–256 行 · `rem:S` · 直证

逐个正时差，在支撑上检验速度块秩。出射速度相异、满足守恒且回返时检验 x、u、u′、b 的环境微分。 任一出射相点在支撑上时 T 自动成立。S 与 T 给出一个统一邻域、低速保持、p³(1+|log p|)、p²、p 三种体积界及主结论。

主要证明见 [CoulombR12.GeometricCriteria.remark\_S](CoulombR12/GeometricCriteria/Shooting.lean#L28)、[CoulombR12.SupportDetails.three](CoulombR12/SupportDetails/Bounds.lean#L33)。

### 例 1　任意给定长度的严格负例

第 7 页 · TeX 第 286–294 行 · `ex:negative` · 直证

每个 S>0 均构造非负、积分为一的 C∞ 紧支撑初值。奇异值下确界跨全部初相与所有 0≤a<b≤S。 c_S<0 且归一化速度块第二奇异值下确界严格为正。位置、速度边缘各自只有恒等欧氏对称，单位权重适用并得到极限。

主要证明见 [CoulombR12.negative\_example](CoulombR12/NegativeExample.lean#L20)。

<a id="sec-1"></a>

## 第 1 节　经典流与回返体积

### 命题 1.1　经典解的存在、唯一性和延拓

第 16 页 · TeX 第 545–554 行 · `p:classical` · 直证

初值为 C_c^{1,1} 概率密度。唯一性与任意同初值紧支撑一阶解比较。延拓只需趋近有限端点的时刻有统一支撑和场导数积分界。 存在正长区间的解，具一致 Lipschitz 相梯度、联合连续且有界的场一二阶空间导数和对称一阶导数。在给定界下延拓到严格更长的区间。

主要证明见 [CoulombR12.Hessian.proposition\_classical](CoulombR12/Hessian/Classical.lean#L41)。

### 引理 1.2　显式初始时间

第 17 页 · TeX 第 580–588 行 · `l:window` · 直证

按欧氏六维梯度、初始速度支撑和初值高度计算 A、M、H。T₀ 取文稿 (C) 的三项最小值。 存在至 T₀，空间场导数 ≤H，带 t 的时间积分 ≤1/128。该区间还满足单位权重条件。

主要证明见 [CoulombR12.Window.lemma\_1\_2\_window](CoulombR12/Classical/Window.lean#L313)、[CoulombR12.mean\_field\_explicit\_window](CoulombR12/Convergence/Theorem.lean#L77)。

### 引理 1.3　局部分离和两位置密度

第 19 页 · TeX 第 689–704 行 · `l:separation` · 直证

先给定背景，再定局部时差和分离常数。允许任一时间顺序，速度绝对连续且变分系数几乎处处属于指定闭凸包。 得到 c|b−a||v| 下界。两时刻位置律相对体积的密度 ≤C|t−t′|^(−3)，覆盖有界密度与有界相域上的限制体积。

主要证明见 [CoulombR12.SeparationDetails.lemma\_separation](CoulombR12/SeparationDetails/Separation.lean#L22)。

<a id="sec-2"></a>

## 第 2 节　从粒子群到轨迹误差

### 备注 3　背景场及外部冲量的物理解释

第 23 页 · TeX 第 774–780 行 · 原稿无标签 · 释义

在完整动力学中取试验群的背景 E 和 B=0。 核对外力差的时间积分与扰动界。文中的物理解释不单列为推论。

主要证明见 [CoulombR3.Section1.bulkRemainderIntegrand\_eq\_subSystemB](CoulombR3/Section1/BulkProof.lean#L1774)、[CoulombR12.Detail.uniform\_bulk](CoulombR12/Detail/Uniform.lean#L18)。

### 命题 2.1　排斥体系的占时覆盖

第 23 页 · TeX 第 782–796 行 · `p:occupation` · 直证

固定 k_*、L₀、G₀、M、a 后统一取区间数上界。一般支要求时长 ≤1 和 Q≥aN^(−1/3)，零扰动支只需 Q>0。 只要 p≥a/(NQ²)，每一对不同指标的高速或近距直接相互作用访问集，都可用至多 C 个长度 ≤p/Q 的区间覆盖。

主要证明见 [CoulombR12.BlockSecants.proposition\_occupation](CoulombR12/BlockSecants/Occupation.lean#L22)。

### 引理 2.2　先验总界与冲量

第 26 页 · TeX 第 901–913 行 · `l:weight` · 直证

固定群参数和标签上界。对每个相互作用对及任意可测时间子集使用同一常数。 控制位置、速度、变差、倒间距和冲量之和，并得 I²≤CW/N 与 I≤C(𝒟/N)^(1/3)。

主要证明见 [CoulombR12.ImpulseDetails.weight](CoulombR12/ImpulseDetails/Weight.lean#L27)。

### 引理 2.3　库仑力的割线核

第 27 页 · TeX 第 963–973 行 · `l:secant` · 直证

两群共享 N、终点与参数界。每群任选一个相互作用对，遍历全部时间块。 点态割线核分子可取 2。核的块积分由 A₀ log N 和两组相邻块权重和的几何平均控制，零块为空。

主要证明见 [CoulombR12.BlockSecants.lemma\_secant](CoulombR12/BlockSecants/Secant.lean#L21)。

### 命题 2.4　所有试验轨迹的统一估计

第 29 页 · TeX 第 1046–1065 行 · `p:test` · 直证

先定 C，再取 0<γ<1/20 及充分大 N。对每个至多 N 个尺度的确定列表，事件同时遍历前缀、可依样本选择的探针和长度 ≤h 的窗口。 概率 ≥1−exp(−N^γ)。访问数、两项绝对积分和带符号误差分别有对应界。单条独立特征的两项全程积分估计无事件限制。

主要证明见 [CoulombR12.ProbeDetails.proposition\_test](CoulombR12/ProbeDetails/Uniform.lean#L23)、[CoulombR12.ProbeDetails.deterministic](CoulombR12/ProbeDetails/Deterministic.lean#L39)。

### 命题 2.5　物理系统的强分量和余项

第 31 页 · TeX 第 1156–1171 行 · `p:bulk` · 直证

固定 0<β<γ<1/20 和 C_*。初距 ≥1/N，在树条件与臂条件成立的时刻适用。N 的下限和探针事件在选 0<A₀≤1 前确定。 强分量大小 ≤K₀，任一至两个分量组成试验群。所有可接受集满足余项界，真实轨道的上界与 C_* 无关。初距失败概率 ≤C/N。

主要证明见 [CoulombR12.ForceWindow.proposition\_bulk\_windows](CoulombR12/ForceWindow/Full.lean#L26)、[CoulombR12.BulkDetails.proposition\_bulk](CoulombR12/BulkDetails/Main.lean#L22)、[CoulombR12.Detail.proposition\_bulk](CoulombR12/Detail/Bulk.lean#L17)。

### 引理 2.6　两种精度下的试验群覆盖

第 33 页 · TeX 第 1252–1259 行 · `l:poly` · 直证

同场、固定 s 和 b，N⁻¹≤b≤N^(−1/3)，N⁻¹≤δ≤1。允许各标号和等价类，含 s=0。 同类代表的位置误差 ≤Cδb，速度误差 ≤Cb，代表数 ≤exp(C(log N+δ⁻¹))。同时核对 δ=1 和对数网格两种代入。

主要证明见 [CoulombR12.RecordCover.records](CoulombR12/RecordCover/All.lean#L28)、[CoulombR12.Detail.lemma\_poly](CoulombR12/Detail/Net.lean#L89)。

<a id="sec-3"></a>

## 第 3 节　固定端点之间的飞行和路径

### 命题 3.1　与目标无关的异常发射集

第 36 页 · TeX 第 1347–1354 行 · `exception:exceptional` · 直证

发射初相在任意预定有界域，变动相的紧集单独给出。在规定放大尺度满足 O(p^2.999)，固定段数上限。 先选 Borel 坏集，再统一遍历目标。坏集体积 ≤C p^2.03，集外命中质量 ≤C p^0.000001。

主要证明见 [CoulombR12.Exceptional.exceptional\_launches](CoulombR12/Exceptional/Theorem.lean#L30)。

### 引理 3.2　完整导数矩阵的高秩命中体积

第 37 页 · TeX 第 1377–1379 行 · `exception:rankbound` · 直证

在逼近段上取相对速度 ≥p^0.001 且全矩阵第二奇异值 ≥p^0.43 的命中。 发射时间与速度的联合测度 ≤C p^0.1。声明允许更短的闭段。

主要证明见 [CoulombR12.Wide.rankbound](CoulombR12/Wide/Bound.lean#L53)。

### 引理 3.3　共享速度与不同目标

第 38 页 · TeX 第 1422–1427 行 · `exception:sharedlemma` · 直证

固定短时间窗、发射时间和位置，局部双飞行量 ≤p^1.98。候选目标可随速度变化。 共享速度集体积 ≤C p^(1.08−2σ)，其中 σ=1/40000。

主要证明见 [CoulombR12.Rectangular.sharedlemma](CoulombR12/Rectangular/Shared.lean#L91)。

### 引理 3.4　单个中间顶点的积分规则

第 42 页 · TeX 第 1558–1571 行 · `l:two` · 直证

使用初始密度下单个独立特征的积分。短区间上允许两条边分别选择速度测试，包括 q=1 的省略情形。 一阶、平方、双边与混合四项同常数可控。双边项要求 ℓ≥b，保留 b/(qq′ℓ) 及 min(1,ℓ)，并验两种充分条件。

主要证明见 [CoulombR12.ContactRules.lemma\_two](CoulombR12/ContactRules/All.lean#L24)。

### 引理 3.5　路径中间顶点的独立积分

第 43 页 · TeX 第 1605–1612 行 · `l:path` · 直证

d=k+1≥2，k 个内点初相取原始乘积律。每条边 p_j q_j≥b，端点允许重合。 期望 ≤C_d sup_{b≤λ≤1}ℬ_λ。d≥3 另给 C_d/b，此界对有界可测端点即成立。

主要证明见 [CoulombR12.PathProduct.lemma\_path](CoulombR12/PathProduct/Path.lean#L26)。

<a id="sec-4"></a>

## 第 4 节　物理遭遇和停止测试

### 引理 4.1　孤立对的速度尺度与短时分离

第 47 页 · TeX 第 1797–1802 行 · `pass:short` · 直证

在已有试验群界的真实前缀上，先由 T、L₀ 选 ℓ_b，满足 4ℓ_b<T。隔离检验控制两个单标签余项。 q(t)、q(0)、前缀最大值 Q 可比。任意时差 ≤4ℓ_b 都有 Q(b−a)≤C(r(a)+r(b))。

主要证明见 [CoulombR12.Encounters.pass\_short](CoulombR12/Encounters/Short.lean#L57)。

### 引理 4.2　物理遭遇的质量与时间尾部

第 48 页 · TeX 第 1830–1873 行 · `l:pulse` · 直证

依第 1826 行改用 Q=q(0)。全前缀最早极小点、局部极小点及相隔 ℓ_b 的次峰分开定义，M≥1 任取。 同步给出尺度关系、短区间轮廓、子集质量、Qw 与 D*、冲量、首矩、M^(−2) 尾项及时间密度上界。

主要证明见 [CoulombR12.PulseDetails.lemma\_pulse](CoulombR12/PulseDetails/PhysicalPair.lean#L23)、[CoulombR12.IndividualDetails.all\_pairs](CoulombR12/IndividualDetails/Event.lean#L27)。

### 命题 4.3　物理质量的分级和大角匹配

第 53 页 · TeX 第 2084–2105 行 · `p:local` · 直证

共同停止前缀，列出的每个 ν 用 χ=ν/1000，采用终稿的参数次序。按隔离、弱 D*、最近相遇的顺序判别。 w≥N^(2λ) 推出隔离，w>N^0.7 时余项 ≤N^(−0.3)。验证最近类未标记、大角度匹配、邻边界、角窗口和反向局部测试。

主要证明见 [CoulombR12.Encounters.proposition\_local](CoulombR12/Encounters/Local.lean#L57)、[CoulombR12.Passages.Angles.Calibration.angular](CoulombR12/Angles/Theorem.lean#L42)。

### 引理 4.4　硬碰撞的开普勒预测

第 55 页 · TeX 第 2195–2211 行 · `l:hardpredict` · 直证

固定 C₇，w>N^0.7，钉点满足 r(t₊)≤C₇p。负时刻按自由延拓回推到 t₊。 比较运动满足 z″=2K(z)/N 及所给位置速度初值。总冲量 ≤C Q，力误差 ≤N^(−1/8)，两侧在 H=N^(−1/4) 有速度下界和尾积分界。

主要证明见 [CoulombR12.Encounters.hardpredict](CoulombR12/Encounters/Hard.lean#L94)。

### 引理 4.5　两个前缀的混合脉冲

第 57 页 · TeX 第 2267–2281 行 · `l:mixedpulse` · 直证

两份初相、停止时间、强图可以不同。共同区间在首条边主段内时，只要求首条边隔离，质量按各自整段计算。 带宽度的积分由两权重几何平均及对数因子控制。单中心给出 (√(IĨ)+Ĩ)/Q 界，双主段的最佳中心给出最小偏角的 1/4 次幂。

主要证明见 [CoulombR12.TwoPrefixes.lemma\_mixedpulse](CoulombR12/TwoPrefixes/All.lean#L47)。

### 引理 4.6　未标记边的混合矩传递

第 59 页 · TeX 第 2364–2370 行 · `transfer:mix` · 直证

未标记边的两份前缀分别检验。轻权重分支无需共同初相，另一分支只固定对应两端初相。 两权重均 ≤N^b₊+N^(2ε) 则 m_e≤N^(−ν₁/5000)。同初相时绝对界与 A₀ 无关，两角匹配交集外保留该幂。

主要证明见 [CoulombR12.Encounters.joint](CoulombR12/Encounters/Joint.lean#L27)、[CoulombR12.Passages.Marks.transfer\_mix](CoulombR12/Marks/Transfer.lean#L73)。

<a id="sec-5"></a>

## 第 5 节　路径、打包与树上比较

### 命题 5.1　短路族的一致上界

第 61 页 · TeX 第 2434–2441 行 · `p:fan` · 直证

先定 M₀ 再取 A₀、臂常数及充分大 N。在原始初相乘积律下结合独立好事件、共同停止条件和至 302m₀ 边的树界。 补集概率有正幂衰减。任意两个端点间由在场边组成、长 2 至 300 的内部顶点互不相交路径至多 M₀ 条，含同端点的圈。

主要证明见 [CoulombR12.FanDetail.proposition\_fan](CoulombR12/FanDetail/Event.lean#L61)、[CoulombR12.FanDetail.trees\_of\_bound](CoulombR12/FanDetail/Trees.lean#L98)。

### 引理 5.2　现存弦的打包

第 65 页 · TeX 第 2570–2576 行 · `l:pack` · 直证

任取 n≥1 及扇形路径上界 M₀。满足条件的弦数至少 K(n,M₀)。 或有 n 个顶点不交的短圈，或有至少 2n 条定向弦。半径 32 的球互斥并避开根和远端，至少 n 个球具有规定的 1 至 5 条四边路径带。

主要证明见 [CoulombR12.Bands.pack](CoulombR12/Bands/Pack.lean#L25)。

### 命题 5.3　固定根相位下单弦与多弦的粗积分

第 68 页 · TeX 第 2675–2684 行 · `p:rough` · 直证

按正文保留短圈的历史、钉点密度与比较限制。根的初相固定。固定子树时，弦路径或全在外，或至少八条边在外。 单弦以及固定截面给出 C^k N^(−d₀)。每个 r≥1，若弦数达到 K(2r,M₀)，积测度界为 C^k N^(−d₀r)。

主要证明见 [CoulombR12.PinVolume.proposition\_rough](CoulombR12/PinVolume/Rough.lean#L96)。

<a id="sec-6"></a>

## 第 6 节　图权、秩和森林选择

### 定理 B　定理 B，图权和的秩传播

第 77 页 · TeX 第 2887–2896 行 · `thm:rank` · 沿用

只按 R 选 C_R 和 η_R。遍历 K≥1、5K≤R、D≥1、λ₀≥0、非负权与满足两种单调性的 φ。核对惩罚权精确覆盖及 λ₀≥1/D 或大图权为零。 在 φ_K≥C_R log(2+D) 下，从 K≤j<5K 的指数界推出 5K≤g≤R 的 (1+η_R) 倍指数界。

主要证明见 [CoulombR3.Section2.rank\_propagation\_uniform\_paper](CoulombR3/Section2/RankPaper.lean#L51)。

### 定理 C　定理 C，扩张和删边选择

第 81 页 · TeX 第 3284–3301 行 · `thm:extract` · 沿用

有限图、n≥1、Z>0，任意非负秩权和正扩张阈值。删边对两端都在图中的非图边求标记和。 概率界同时含 (n+1)2ⁿ 的扩张项和 (n+1)² 的秩降一或二项。s_g 全零时无需删边不等式。

主要证明见 [CoulombR3.Section2.selection\_by\_extension\_and\_deletion](CoulombR3/Section2/Selection.lean#L1390)、[CoulombR3.Section2.selection\_by\_extension\_when\_thresholds\_vanish](CoulombR3/Section2/Selection.lean#L1461)。

### 引理 6.1　两轮剪枝后的标记变差与拼接

第 82 页 · TeX 第 3432–3438 行 · `l:join` · 直证

两子图边不交，共享至多 d 个顶点，不要求连通。 变差随包含单调。存在每边介于 0 和 2 的分配，总和等于 u(H)，两部分分配误差及可加性误差均 ≤18d。

主要证明见 [CoulombR12.StampJoin.lemma\_join](CoulombR12/StampJoin/Sharp.lean#L20)、[CoulombR12.StampJoin.monotone](CoulombR12/StampJoin/Deficit.lean#L73)。

### 引理 6.2　带罚图权的大小尾界

第 84 页 · TeX 第 3488–3494 行 · `l:tails` · 沿用

给定 c>0、B≥2、Z_g≤N²，遍历 g≤R 和 D≥100。 秩不超过 R 且大小至少 D 的全部带标记图的总权 ≤(R+1)²N^(4−D²/100)。

主要证明见 [CoulombR3.Section2.tails\_eventually](CoulombR3/Section2/TerminalPaper.lean#L99)。

### 命题 6.3　末段秩阈值的严格改进

第 85 页 · TeX 第 3522–3528 行 · `p:terminal` · 沿用

用 t_j 首次达到 −30 与 −64 的秩定 G、R。充分大 N，在所有 0≤j≤R 上假设非严格界。 对每个 G≤j≤R 同时得到 Z_j<N^(t_j)，两端均包括。

主要证明见 [CoulombR3.Section2.section\_2\_8](CoulombR3/Section2/TerminalPaper.lean#L126)、[CoulombR3.Section2.terminal\_uniform](CoulombR3/Section2/Terminal.lean#L2304)。

### 命题 6.4　带条件时间分配的半质量选择

第 87 页 · TeX 第 3605–3620 行 · `p:selection` · 沿用

固定 0<ε<α/10 和 d₁>0，依次选 B、c、N。给定标记后，各边独立赋时。区分普通图及含指定子图的加权和。 至少一半原总质量同时满足秩和大小限制、全部扩张界、圈边下界以及避开例外时刻。t_{g+j}≤−60 时另有 N^(−20) 界。

主要证明见 [CoulombR12.SelectedMass.proposition\_selection](CoulombR12/SelectedMass/Full.lean#L19)、[CoulombR3.Section2.proposition\_2\_9\_selection\_paper](CoulombR3/Section2/DominantLaw.lean#L78)。

### 引理 6.5　圈的分位区间分离与宽度

第 89 页 · TeX 第 3756–3765 行 · `l:span` · 直证

任意简单圈取不同两边，时间在指定分位区间内任意选择。另区分未标记孤立、达到峰高门槛和最近类。 间隔 ≥Δ(C)/3。未标记孤立边的四分位长度控制宽度，达峰高时有中心包含。最近类给定半径窗外质量 ≤N^(−1/1000)。

主要证明见 [CoulombR12.CycleTimes.lemma\_span](CoulombR12/CycleTimes/Span.lean#L52)。

### 引理 6.6　最短时隙与圈上截断乘子

第 90 页 · TeX 第 3790–3797 行 · `l:lags` · 直证

仅对指定一组参数排除严格触发，树界用到 k′。任意圈秩 ≤R 的简单图可不连通，允许相同时间和最短间隔并列。 重边圈的边集大小 ≤Rk′。最短 min(R,n−1) 个间隔的截断乘积 ≤b(D) 乘各圈边的乘子。

主要证明见 [CoulombR12.CycleTimes.lemma\_lags](CoulombR12/CycleTimes/Theorem.lean#L33)。

### 引理 6.7　任意合法次序的种子扩张终止和预算

第 92 页 · TeX 第 3881–3888 行 · `l:grow` · 直证

在秩和控制下从任一合格种子出发，两种操作的任意合法顺序均适用。 过程终止，边数 ≤k_lim、秩 <G，封顶因子乘边权积 ≥N^(−2)。只计算新边的负贡献，上界 400(G+1)³α。

主要证明见 [CoulombR12.Enlargement.lemma\_grow](CoulombR12/Enlargement/Theorem.lean#L30)、[CoulombR12.Enlargement.termination](CoulombR12/Enlargement/Step.lean#L28)。

### 命题 6.8　任意标记收缩下的两阶段森林约化

第 93 页 · TeX 第 4014–4035 行 · `p:reduce` · 直证

允许收缩任意标记子集。指定图时外部先做，内部可预删一条未标记圈边。按表顺序应用首条可用规则。 同一有根森林遗漏少于 2G 边，满足度二方向要求和同步圈界。恢复被删的桥得到树，核对指定部分、至少八条外边条件与单圈最小权选择。

主要证明见 [CoulombR12.ScheduleDetails.proposition\_reduce](CoulombR12/ScheduleDetails/Reduction.lean#L50)、[CoulombR12.ForestRules.proposition\_reduce](CoulombR12/ForestRules/Theorem.lean#L50)。

<a id="sec-7"></a>

## 第 7 节　传递估计与测量坐标

### 引理 7.1　游走支撑上的标记变差

第 97 页 · TeX 第 4115–4117 行 · `l:walkshape` · 直证

正长度游走，支撑圈秩 ≤R，至多 M 条正则边重复，重复的非正则边构成匹配。支撑边数 ≤200cL，每条保留一次。 正序、反序以及调一格的时间标号均得 u(D)≤409+144R+8M。

主要证明见 [CoulombR12.WordBounds.lemma\_walkshape](CoulombR12/WordBounds/Shape.lean#L26)。

### 引理 7.2　固定支撑上全长度外部游走积分

第 98 页 · TeX 第 4145–4152 行 · `l:walkintegral` · 直证

两历史在外部同初相并满足边界条件。每条支撑边接触外部。对固定非空支撑，按全部长度求和。 正、反向权和分别保留 N^(−m₁σ₀)、两历史权的几何平均和 (C A₀ L)^n。指数底数中的 C 先于 A₀ 选定。

主要证明见 [CoulombR12.WordBounds.lemma\_walkintegral](CoulombR12/WordBounds/Theorem.lean#L51)、[CoulombR12.WordBounds.Two.both](CoulombR12/WordBounds/Both.lean#L97)。

### 命题 7.3　外部位置响应与回传估计

第 99 页 · TeX 第 4205–4220 行 · `p:outside` · 直证

内域给定 [0,1] 值可测信号，外域初始变化为零。在两历史的共同前缀上估计。 非负积分方程存在唯一解，位置 ≤N²，仅外域传回的积分 ≤N^(−min(α,σ₀)/2)。逐项取绝对值和矩阵方程也成立。

主要证明见 [CoulombR12.ExteriorResponse.proposition\_outside](CoulombR12/ExteriorResponse/Outside.lean#L56)、[CoulombR3.Section3.Exterior.solve\_outside](CoulombR3/Section3/ExternalSolution.lean#L366)。

### 命题 7.4　沿简单路径与联合块的双向相传递

第 101 页 · TeX 第 4302–4306 行 · `p:diag` · 直证

先任取 C₉≥1 再取 A₀。简单路径包括单点，各次区间允许反向，总长度 ≤C₉T。 有序积范数 ≤N^(6ε)。标记边两份峰高均 ≤N^(4ν′) 时双向传递的指数为 6ε+8(J₀+1)ν′。

主要证明见 [CoulombR12.ExteriorResponse.proposition\_diag](CoulombR12/ExteriorResponse/Diagonal.lean#L86)。

### 引理 7.5　改换取时律后的保留质量

第 105 页 · TeX 第 4480–4493 行 · `l:goodtimes` · 直证

旧时间标号见证扩张界，预先按图选化简和规定时段，再用各边新的乘积律取时。 去掉变差惩罚后加绝对因子 40^k 至少保留总质量一半，同时满足点尺度、指定时段、新标号变差及中心窗要求。

主要证明见 [CoulombR12.ChosenTimes.lemma\_goodtimes](CoulombR12/ChosenTimes/Theorem.lean#L30)、[CoulombR12.ChosenTimes.retain](CoulombR12/ChosenTimes/Retained.lean#L43)。

### 引理 7.6　测量时刻的森林、删除和同步路径矩

第 107 页 · TeX 第 4534–4557 行 · `l:pinmoments` · 直证

两份历史取同图、同取时和相同的非配对森林角匹配。C₁₁ 先于 A₀，所有级和删边阶段统一。 普通与匹配边分别给出首矩、窗外尾和邻边质量界。分列弱边、度二和指定删边的核积分。同步路径无配对边且总首矩 ≤N^(−3a_j/2)。

主要证明见 [CoulombR12.PinEstimates.lemma\_pinmoments](CoulombR12/PinEstimates/Theorem.lean#L70)、[CoulombR12.PinEstimates.estimates](CoulombR12/PinEstimates/Bounds.lean#L65)。

### 命题 7.7　固定测量映射的单射性和雅可比下界

第 108 页 · TeX 第 4598–4609 行 · `p:coordinates` · 直证

固定外部初相、图和离散选择、测量时间、锚点与方向。输入域是存在满足条件的物理前缀和见证的初值。 固定时刻的光滑测量映射在该域上单射，绝对 Jacobian 行列式 ≥1/2。导数不涉及前缀端点。

主要证明见 [CoulombR12.FixedCoordinates.proposition\_coordinates](CoulombR12/FixedCoordinates/Theorem.lean#L44)、[CoulombR12.FixedCoordinates.abs\_det](CoulombR12/FixedCoordinates/Orientation.lean#L55)。

### 命题 7.8　恢复删边后的共同前缀比较

第 112 页 · TeX 第 4776–4787 行 · `p:restore` · 直证

固定一个根，其余根的绝对测量可变。恢复桥相对测量误差 ≤C₁₂P₀，两份前缀可不同长且外部初相可不同。 共同前缀上全部相关顶点的位置与速度差之和的上确界 ≤C P₀。适用于每个 d≥b₊。

主要证明见 [CoulombR12.BridgeEstimates.proposition\_restore](CoulombR12/BridgeEstimates/Theorem.lean#L82)、[CoulombR12.BridgeEstimates.with\_curvature](CoulombR12/BridgeEstimates/Theorem.lean#L62)。

<a id="sec-8"></a>

## 第 8 节　树积分与初次出现

### 引理 8.1　放大弱边的条件积分与混合积分

第 115 页 · TeX 第 4926–4928 行 · `encounter:inflate` · 直证

固定根及其余针，任取待积分的非指定放大弱边，幂次从 1 到 5/4。 相容截面的乘积积分每边 ≤1，另有 1/(X⌈log N⌉) 界，可与标记边变量按深度递减依次积分。

主要证明见 [CoulombR12.InflatedSections.lemma\_inflate](CoulombR12/InflatedSections/Theorem.lean#L43)、[CoulombR12.MixedPins.tree\_section](CoulombR12/MixedPins/TreeSection.lean#L110)。

### 命题 8.2　测量换元、桥盒体积与附加测量变体

第 117 页 · TeX 第 4964–4992 行 · `p:vol` · 直证

任取 Borel 限制、非负可测函数和右侧上集。对每个相容历史及每个允许的桥代表，要求右函数支配左函数乘弱边权重比。 左侧按原始初相和树时间积分，右侧按根和树钉点积分，因子含密度上界的 k+1 次幂、N^(−#E(D)) 及每座恢复桥的 N^(12d) 与对数代价。

主要证明见 [CoulombR12.PrefixVolume.proposition\_vol](CoulombR12/PrefixVolume/Theorem.lean#L63)、[CoulombR12.PrefixVolume.classical\_volume](CoulombR12/PrefixVolume/Theorem.lean#L92)。

### 引理 8.3　逐次切割中的父点直径与独立飞行

第 118 页 · TeX 第 5035–5042 行 · `cut:cut` · 直证

按父点深度递减，同深度先弱边。保留根和剩余分量的锚点，可变分离标记的测量时刻。 父点初相截面直径 ≤C R_Q N^(3ϱ+5d)。给出固定测量时刻、共同时刻及对一条固定独立飞行的比较，包含固定指定子树情形。

主要证明见 [CoulombR12.PrefixCuts.lemma\_cut](CoulombR12/PrefixCuts/Theorem.lean#L70)、[CoulombR12.PrefixCuts.classical\_cut](CoulombR12/PrefixCuts/Theorem.lean#L92)。

### 命题 8.4　普通测度下的粗比较积分

第 124 页 · TeX 第 5174–5199 行 · `p:usecoarse` · 直证

短路径保留实测条件。指定子树时固定其钉点，绝对根时刻由子树确定或为零。多弦时使用同一前缀的在场、路径和扇形限制。 单弦全积分和每个固定截面的界为 C^k N^(−d₀)。达到 K(2r,M₀) 条弦后全积分 ≤C^k N^(−rd₀)。

主要证明见 [CoulombR12.TreePrices.proposition\_usecoarse](CoulombR12/TreePrices/Theorem.lean#L51)、[CoulombR12.TreePrices.paper\_exponent](CoulombR12/TreePrices/Theorem.lean#L44)。

### 引理 8.5　两次剪枝后的树求和

第 126 页 · TeX 第 5270–5277 行 · `l:treesum` · 沿用

固定 z>0、U_*，m=⌈log N⌉。遍历 N≥3、0≤c≤1。 对所有 1≤n≤⌊1+100c log N⌋ 求和，带 zⁿ/n! 的标号树通过率之和由与 N 无关的常数控制。

主要证明见 [CoulombR12.CountEstimates.lemma\_treesum](CoulombR12/CountEstimates/Sum.lean#L55)、[CoulombR3.Section3.Counting.lemma\_3\_11\_treesum](CoulombR3/Section3/CountTheorem.lean#L29)。

### 命题 8.6　初始时刻无触发和严格秩界

第 127 页 · TeX 第 5315–5317 行 · `p:start` · 直证

原始乘积律下，于时间零同时检查局部、发射、圈和各秩条件。 存在可测初始事件，补集概率按负幂趋零。该事件上无初始触发且每个 g≤R 的秩和严格小于阈值。

主要证明见 [CoulombR12.CountEstimates.proposition\_start](CoulombR12/CountEstimates/Outset.lean#L55)、[CoulombR12.Monitor.no\_zero](CoulombR12/Monitor/Tests.lean#L76)。

### 引理 8.7　弦因素及指定子图的精确消去

第 129 页 · TeX 第 5383–5396 行 · `l:chordfactor` · 直证

一般情形无重的指定删边，指定图 A 内允许重的指定删边。 一般弦乘积连同封顶因子 ≤N^(ζ·弦数)。指定情形精确约掉 A 的权重，仅余外弦逐边截顶和 D_A 上的逆权重。

主要证明见 [CoulombR12.CountEstimates.lemma\_chordfactor](CoulombR12/CountEstimates/Prescribed.lean#L50)、[CoulombR12.Chords.lemma\_cancelA](CoulombR12/Chords/Chord.lean#L62)。

### 命题 8.8　共同停止时刻的秩等式概率

第 130 页 · TeX 第 5416–5418 行 · `p:plain` · 直证

在所述共同初始事件内，于首次触发时遍历 0≤g≤R，使用原始样本概率。 任一秩达到等号的概率为 o(1)。包含该情形的首次触发事件与初始坏集的概率之和有统一正幂衰减。

主要证明见 [CoulombR12.CommonStop.simultaneous](CoulombR12/CommonStop/Theorem.lean#L44)、[CoulombR12.CommonStop.Study.conclusions](CoulombR12/CommonStop/Probability.lean#L55)、[CoulombR12.CommonStop.Study.plain](CoulombR12/CommonStop/Tests.lean#L48)。

### 命题 8.9　指定图的局部代价及概率界

第 132 页 · TeX 第 5493–5517 行 · `p:seedprob` · 直证

有限类型和对数幂次的尺度数。规格权重覆盖事件，主控规则提前选定，统一对外部实现和所有允许的桥代表成立。 局部成本指数 −1−10τ_*−12d n_A 足以得到 −9τ_*+ε 的概率界。允许遗漏边按自身归一化时间律积分，合法的树边换时保留体积约束。

主要证明见 [CoulombR12.CommonStop.Study.proposition\_seedprob](CoulombR12/CommonStop/Specification.lean#L68)、[CoulombR12.CommonStop.simultaneous](CoulombR12/CommonStop/Theorem.lean#L44)、[CoulombR12.Seeds.proposition\_seedprob](CoulombR12/Seeds/Theorem.lean#L95)。

<a id="sec-9"></a>

## 第 9 节　指定图的发射和配对测试

### 引理 9.1　散射外推、分档积分和强偏转

第 138 页 · TeX 第 5650–5662 行 · `encounter:jump` · 直证

中心实测针，主峰在固定正幂壳上，R_Q≤P=o(Q)，两个单标签原函数为 o(Q)。比较常数和 c₂ 先于任意小的指数损失。 远时命中给出同侧比较和有条件的入射外推。小峰或慢速分支给出换针后的平方容差界。未标记大偏角分支的指数为 −1−ϖ/6+o(1)。

主要证明见 [CoulombR12.JumpDetails.lemma\_jump](CoulombR12/JumpDetails/Jump.lean#L51)、[CoulombR12.JumpDetails.little](CoulombR12/JumpDetails/Little.lean#L53)。

### 命题 9.2　速度与相邻边的三种测试

第 145 页 · TeX 第 5848–5850 行 · `p:velocitytests` · 直证

在共同初始事件和同一个首次触发时刻，取 W、D、P 三种相邻边局部测试的并集。 该并集在原始初相律下概率趋于零，统一界为 C N^(−c)，c>0。

主要证明见 [CoulombR12.VelocityCost.proposition\_velocitytests](CoulombR12/VelocityCost/Theorem.lean#L131)、[CoulombR12.CommonStop.Study.conclusions](CoulombR12/CommonStop/Probability.lean#L55)。

### 命题 9.3　共同停止时刻的重复接近

第 146 页 · TeX 第 5898–5900 行 · `p:repeatloc` · 直证

同一初始事件，同一停止时刻。遍历相邻边对的 R 测试。 发生概率有正幂衰减，从而为 o(1)。

主要证明见 [CoulombR12.RepeatCost.proposition\_repeatloc](CoulombR12/RepeatCost/Theorem.lean#L129)、[CoulombR12.CommonStop.Study.conclusions](CoulombR12/CommonStop/Probability.lean#L55)。

<a id="sec-10"></a>

## 第 10 节　循环积分与重复遭遇

### 引理 10.1　短跨度环的时间与顶点相位积分

第 147 页 · TeX 第 5939–5950 行 · `l:lag` · 直证

长度 n≥3 有预定上限，初相有界，负时间自由延拓。0<D₁≤1，D₁≤跨度≤C D₁≤局部时差。 各相点和时刻的联合积分 ≤C_n D₁^(n−4)，因而 ≤C_n/D₁。

主要证明见 [CoulombR12.OccupiedCycle.lag](CoulombR12/OccupiedCycle/Span.lean#L38)、[CoulombR12.CycleIntegral.power](CoulombR12/CycleIntegral/Lag.lean#L45)。

### 引理 10.2　固定跨度、有指定间隔的速度收益和平行双测试

第 148 页 · TeX 第 5966–5973 行 · `encounter:cycle` · 直证

各点独立比较飞行，使用扩大初相集，尺度有固定多项式下限，负时刻保留剪切约束。任意 η>0。 全跨度项 ≤C N^η D^(n−4)。单个指定大间隔时乘 q_e² 后有 √q_g 界，平行双测试给出 1/(q₁q₂)，均只损失任意小幂次。

主要证明见 [CoulombR12.CycleDetails.lemma\_cycle](CoulombR12/CycleDetails/Cycle.lean#L64)、[CoulombR12.CycleDetails.no\_span](CoulombR12/CycleDetails/Spans.lean#L44)。

### 引理 10.3　短路径的内部相位积分

第 150 页 · TeX 第 6033–6044 行 · `cycle:shortpath` · 直证

固定 m≥2、两端飞行及短段中所有时间，任选最大 q 的星号位置。对 m−1 个中间相位积分。 上界 C_m R_p/L_p³ 乘星号时刻的位置接近指示函数，R_p 与 L_p 使用全部路径边。

主要证明见 [CoulombR12.ShortPath.layout](CoulombR12/ShortPath/Propagated.lean#L57)、[CoulombR12.ShortPath.lemma\_shortpath](CoulombR12/ShortPath/Theorem.lean#L53)。

### 引理 10.4　删去一边后仍有跨度的速度收益

第 151 页 · TeX 第 6063–6072 行 · `cycle:gain` · 直证

固定不同的 f、h，去掉 h 后测试时刻直径仍 ≥c>0。顶点按占用集限制。 不要求 f 自身在某个预定大间隔上。积分乘 q_f² 后 ≤C_η N^η √q_h，任意 η>0。

主要证明见 [CoulombR12.DeletedGap.gain](CoulombR12/DeletedGap/Gain.lean#L67)、[CoulombR12.OccupiedCycle.gain](CoulombR12/OccupiedCycle/Gain.lean#L34)。

### 引理 10.5　一个孤立时刻的有符号时间积分

第 151 页 · TeX 第 6079–6094 行 · `cycle:isolated` · 直证

单个时刻 h 与最大速度边的时差 ≥c。两端相位只在各自测试时要求 C A 接近，保留负时间约束。 相对相位按指示密度积分，连同绝对相位、内点和全部时刻，总界 C_η N^η(1+A³/(Q b₀²))。

主要证明见 [CoulombR12.IsolatedDate.Estimate.bound](CoulombR12/IsolatedDate/Theorem.lean#L39)、[CoulombR12.IsolatedDate.lemma\_isolated](CoulombR12/IsolatedDate/Theorem.lean#L74)。

### 命题 10.6　无指定边的秩一或双大权重循环

第 154 页 · TeX 第 6156–6163 行 · `p:twolarge` · 直证

在共同初始事件和停止时刻，A 无指定特殊边。取圈秩一或至少两条不同边达到 N^μ₁ 的并集。 以统一圈测试概率界控制该子事件，得到 o(1)。同时覆盖物理权与图权的版本。

主要证明见 [CoulombR12.CycleEvents.proposition\_twolarge](CoulombR12/CycleEvents/Propositions.lean#L37)、[CoulombR12.CycleEvents.graph\_weights](CoulombR12/CycleEvents/Propositions.lean#L42)、[CoulombR12.CommonStop.simultaneous](CoulombR12/CommonStop/Theorem.lean#L44)。

### 引理 10.7　锚对比较轨道的误差和相位上界

第 156 页 · TeX 第 6262–6264 行 · `l:anchoraccurate` · 直证

使用文稿的 μ₀、μ₁，保留锚边的相对针。达到峰高阈值才要求测量时间位于中心带。 在 [−T̄,s] 整个区间相位误差 ≤C B₁，充分大 N 时严格小于 B₂。在 [−T̄,T] 上相位有一致界。

主要证明见 [CoulombR12.AnchorFlight.lemma\_anchoraccurate](CoulombR12/AnchorFlight/Theorem.lean#L42)。

### 引理 10.8　锚对初始化球的积分

第 157 页 · TeX 第 6298–6306 行 · `l:anchorvolume` · 直证

每个相容历史的每个允许初始化都支配所估因子。固定初始化、时刻和保留针后，余针积分统一 ≤J，按紧限制处理。 存在可测主控。初始相位积分与针积分的总界为 K D Q²J，通常针律取 D 为对数三次幂。

主要证明见 [CoulombR12.AnchorVolume.lemma\_anchorvolume](CoulombR12/AnchorVolume/Theorem.lean#L51)、[CoulombR12.AnchorVolume.ordinary](CoulombR12/AnchorVolume/Ordinary.lean#L53)。

### 引理 10.9　固定锚对后一条额外弦的条件积分

第 158 页 · TeX 第 6330–6334 行 · `l:onechord` · 直证

弦及除 h 外的树路径有 N^(−α₀) 下界，实测边满足点尺度。投影保留同一见证前缀。 对测量时刻初始化、固定标记对、低权重三种选择，截面指标的 J 有 N^(−η/1000) 界。固定两条比较路径后才积分普通针。

主要证明见 [CoulombR12.MeasuredChord.lemma\_onechord](CoulombR12/MeasuredChord/Theorem.lean#L97)、[CoulombR12.MeasuredChord.lemma\_onechord\_fixed](CoulombR12/MeasuredChord/Theorem.lean#L72)。

### 命题 10.10　大权重与大角度同时出现的未标记循环

第 160 页 · TeX 第 6396–6400 行 · `p:nearanglecycle` · 直证

未标记规格中同一条 h 同时满足 w_h≥N^μ₀ 与 θ_h≥N^(−2ι)。 在原始初相律下，该圈触发子事件概率有正幂衰减，故为 o(1)。

主要证明见 [CoulombR12.CycleEvents.proposition\_nearanglecycle](CoulombR12/CycleEvents/Propositions.lean#L49)、[CoulombR12.CommonStop.simultaneous](CoulombR12/CommonStop/Theorem.lean#L44)。

### 命题 10.11　共同停止时刻的区间测试

第 160 页 · TeX 第 6420–6422 行 · `p:interval` · 直证

共同初始事件和首次停止时刻。取参数列表上所有区间测试的并集。 用同一正幂衰减控制并集，概率为 o(1)。

主要证明见 [CoulombR12.IntervalChord.proposition\_interval](CoulombR12/IntervalChord/Theorem.lean#L85)、[CoulombR12.CommonStop.Study.conclusions](CoulombR12/CommonStop/Probability.lean#L55)。

<a id="sec-11"></a>

## 第 11 节　两个独立圈的图

### 引理 11.1　原始局部代价下的双弦比较和尺度求和

第 171 页 · TeX 第 6757–6770 行 · `l:twoint` · 直证

取 B₀=1，分低权和单重边两种情形，对固定尺度、固定比较对及紧限制的 I₂ 取上确界。 低权因子为 N^(−2+24μ₀+8α+δ_A)。重边将 μ₀ 换为 μ₁ 并再乘 N^(−M)Q²。对数次数分别为 3k+6、3k+9，k 为顶点数上界。

主要证明见 [CoulombR12.FreeFactor.lemma\_twoint\_low](CoulombR12/FreeFactor/Theorem.lean#L57)、[CoulombR12.HeavyFactor.lemma\_twoint\_high](CoulombR12/HeavyFactor/Theorem.lean#L63)。

### 引理 11.2　双循环中各对顶点的占时核和速度下界

第 172 页 · TeX 第 6815–6831 行 · `l:pairkernel` · 直证

每个允许配置在 [−T̄,s] 上使用相同的真实历史。λ 从 B₃ 起，普通边和固定边分别处理。 一般对给 C N^(1/3)/b。普通边有 P_e q_e≥b_∘、相对速度和 C/(bq_e) 界。固定边为 C/(bQ)，联向同一第三点的两边之一同时满足两项要求。

主要证明见 [CoulombR12.PairKernel.assemble](CoulombR12/PairKernel/Theorem.lean#L60)、[CoulombR12.PairKernel.lemma\_pairkernel](CoulombR12/PairKernel/Theorem.lean#L81)。

### 引理 11.3　共同自由顶点的双边积分及小速度增益

第 173 页 · TeX 第 6867–6873 行 · `l:improvedtwo` · 直证

两条普通测试边共享自由相位。只在两测试时刻之间对较慢边使用速度界，两个速度次序均可。 对共同相位和两时刻联合积分的上界为 C min(q,q′) 乘半径 max(P,P′,B₃) 的核。

主要证明见 [CoulombR12.ShortTwo.joint](CoulombR12/ShortTwo/Joint.lean#L26)、[CoulombR12.ShortTwo.lemma\_improvedtwo](CoulombR12/ShortTwo/Improved.lean#L32)。

### 引理 11.4　全自由秩二图的滞后积分

第 174 页 · TeX 第 6982–6987 行 · `l:intlow` · 直证

低权情形保留两弦、时差下界与短圈跨度限制，固定规模后统一取常数。 I₂≤C b⁻¹ N^(1/3+μ₀+2a′)。有限短区间覆盖的选取已计入。

主要证明见 [CoulombR12.TwoIntegral.lemma\_intlow](CoulombR12/TwoIntegral/Theorem.lean#L60)、[CoulombR12.TwoCover.small\_intlow](CoulombR12/TwoCover/Theorem.lean#L59)。

### 引理 11.5　固定重边的秩二积分及两档损失

第 175 页 · TeX 第 7000–7009 行 · `l:inthigh` · 直证

单重边固定比较对，积分余相位和非固定边时刻。常数与固定对、N 及尺度无关。 I₂≤C D_M/(bQ)²。M≤1/2−ι 时 D_M=1，严格超过才取 N^(1/3)。

主要证明见 [CoulombR12.TwoIntegral.lemma\_inthigh](CoulombR12/TwoIntegral/Theorem.lean#L38)、[CoulombR12.TwoCover.small\_inthigh](CoulombR12/TwoCover/Theorem.lean#L40)。

### 命题 11.6　全部循环停止测试

第 181 页 · TeX 第 7191–7193 行 · `p:cycles` · 直证

共同初始事件上，取同一停止时刻的所有圈测试和规格。 存在 c_cyc>0，整个并集概率为 O(N^(−c_cyc))。进一步限制的子事件也适用。

主要证明见 [CoulombR12.CycleCost.proposition\_cycletests](CoulombR12/CycleCost/Theorem.lean#L87)、[CoulombR12.CommonStop.Study.conclusions](CoulombR12/CommonStop/Probability.lean#L55)、[CoulombR12.CommonStop.simultaneous](CoulombR12/CommonStop/Theorem.lean#L44)。

<a id="sec-12"></a>

## 第 12 节　粒子系统的收敛

### 命题 12.1　未截断动力学、积分力误差和原始标签

第 182 页 · TeX 第 7226–7240 行 · `p:rates` · 直证

本节按第 7224 行取 0<T≤1，0<ε<1/12。初相按未条件化的 f₀ 乘积律。每个正 N 上使用共同常数。 逐标签先在时间上对位置差、速度差、实际位置处加速度偏差原函数之和取上确界，再平方平均，界为 N^(−1+ε)。同一事件含真实轨道的四项界。

主要证明见 [CoulombR12.OriginalLabels.chapter](CoulombR12/OriginalLabels/Chapter.lean#L28)、[CoulombR12.OriginalLabels.primitive\_eq](CoulombR12/OriginalLabels/Force.lean#L42)、[CoulombR12.Rates.normalizedWeighted](CoulombR12/Convergence/Full.lean#L37)。

### 命题 12.2　W₂ 双边界、两项能量误差和矩收敛

第 185 页 · TeX 第 7321–7334 行 · `p:limits` · 直证

沿用收敛节的假设和事件，对全部 t∈[0,T]，另取任意实数 1≤p<3。 W₂ 上下两界同阶 N^(−1/6)。两能量误差之和 ≤N^(−1/2+ε)。W₂² 加两误差再取时间上确界的无条件 Lᵖ 范数趋零。

主要证明见 [CoulombR12.OriginalLabels.chapter](CoulombR12/OriginalLabels/Chapter.lean#L28)、[CoulombR12.Rates.joint\_estimates](CoulombR12/Convergence/Chapter.lean#L28)、[CoulombR12.Rates.proposition\_limits](CoulombR12/Convergence/Chapter.lean#L61)。

### 命题 12.3　边缘全变差、固定标签路径与联合分布

第 186 页 · TeX 第 7372–7383 行 · `p:tv` · 直证

同一组常数适用全部 1≤k≤N 和全部时间。固定 k 的极限使用原先耦合和最初 k 个标签。 全变差 ≤C N^(−d_*)+C√(k N^(−1/2+ε/2))。路径在一致范数中依概率收敛到独立特征，单时刻联合律的 W₂ 收敛对时间一致。

主要证明见 [CoulombR12.OriginalLabels.chapter](CoulombR12/OriginalLabels/Chapter.lean#L28)、[CoulombR12.Rates.proposition\_tv](CoulombR12/Convergence/Chapter.lean#L72)、[CoulombR12.Consequences.fixed\_joint](CoulombR12/Consequences/Joint.lean#L44)。

<a id="supplement"></a>

## 正文中的结论、推论和比较

这 33 组条目补充编号环境外的结果和关键比较。定义与证明步骤另见离线索引。

### 两条方程与耦合

TeX 第 119–146 行。以时间零的相同相点启动。Vlasov 场由给定解积分确定，权重初值由二时刻流反推。换序后的积分包含两个时间方向。

证明入口见 [CoulombR12.Main.almost\_sure\_motion](CoulombR12/Convergence/Observables.lean#L225)、[CoulombR12.Statement.phase\_solves](CoulombR12/Statement/Flow.lean#L27)、[CoulombR12.Statement.phase\_unique](CoulombR12/Statement/Flow.lean#L34)。

### 经验测度、增长边缘与路径全变差

TeX 第 194–205 行。由统一速率推出经验测度依概率收敛和小阶增长边缘的极限。T>0 且 N≥2 时，单标签路径律的全变差恰为一。

证明入口见 [CoulombR12.Consequences.corollaries](CoulombR12/Consequences/All.lean#L28)、[CoulombR12.Consequences.empirical](CoulombR12/Consequences/Limits.lean#L27)、[CoulombR12.Consequences.growing](CoulombR12/Consequences/Limits.lean#L47)。

### 显式时间及暖数据

TeX 第 258–285 行。时间按 (C) 取值，保留位置速度六维欧氏梯度。条件速度密度在开球内严格为正。椭球例按原公式归一化并排除轴对称。

证明入口见 [CoulombR12.Window.lemma\_1\_2\_window](CoulombR12/Classical/Window.lean#L313)、[CoulombR12.Returns.window\_separates](CoulombR12/Returns/Unit.lean#L108)、[CoulombR12.Returns.unit\_window](CoulombR12/Returns/Unit.lean#L117)。

### 径向特征与速度控制

TeX 第 296–304 行。用旋转不变的光滑种子固定非零角动量。入射段控制速度，出射段控制修正能量，先前进再作时间反演，得到双向解。

证明入口见 [CoulombR12.RadialExample.valid](CoulombR12/RadialExample/Seed.lean#L86)、[CoulombR12.Radial.profile](CoulombR12/Radial/Profile.lean#L43)、[CoulombR12.Radial.enclosed](CoulombR12/Radial/Mass.lean#L62)。

### 临界区间与射击核

TeX 第 306–313 行。在平移后的对称解上寻找方向泛函的第一临界点。零端点的非零 Jacobi 场必跨越全区间，正标量振幅由 Wronskian 恒等式确定至常数因子。对每个发射点，直接证明核的维数至多为一。

证明入口见 [CoulombR12.Radial.negative](CoulombR12/Radial/Exterior.lean#L38)、[CoulombR12.Radial.tangent](CoulombR12/Radial/Sign.lean#L68)、[CoulombR12.RadialExample.test](CoulombR12/RadialExample/Plateau.lean#L39)。

### 所有发射点上的一致性及时间伸缩

TeX 第 315–324 行。在无穷远处统一趋于恒等，在剩余紧集使用连续性，允许时间差趋零。令 λ=b³ 后空间、速度分别按 b²、b⁻¹ 变化。

证明入口见 [CoulombR12.RankTest.matrix\_mul](CoulombR12/RankTest/Flight.lean#L76)、[CoulombR12.RankTest.matrix\_self](CoulombR12/RankTest/Flight.lean#L72)、[CoulombR12.Escape.estimate](CoulombR12/Escape/Matrix.lean#L58)。

### 扰动与两个边缘的平凡对称群

TeX 第 326–334 行。在共同的紧支撑约束下控制小扰动。以几何可辨认的标记破坏位置和速度边缘的全部非恒等刚性对称。

证明入口见 [CoulombR12.Dependence.equation](CoulombR12/Dependence/Path.lean#L44)、[CoulombR12.Dependence.deriv](CoulombR12/Dependence/Path.lean#L52)、[CoulombR12.Dependence.stable](CoulombR12/Dependence/Stable.lean#L30)。

### 局部幂次的临界值

TeX 第 353–354 行。在正指数范围内，文献讨论中的 γ 上界推出 p>3/2。Lean 另证该不等式等价于分母为正。[Duerinckx–Jabin 定理 1.1 的式 (1.11)](https://arxiv.org/pdf/2608.04104v3#page=5) 已要求 γ ≥ 0，因此在所引范围内分母为正。

证明入口见 [CoulombR3.Section4.Singularity.local\_Lp](CoulombR3/Section4/SingularityThreshold.lean#L43)、[CoulombR12.RemarkDetails.exponent](CoulombR12/RemarkDetails/LocalPower.lean#L20)、[CoulombR12.RemarkDetails.local\_power](CoulombR12/RemarkDetails/LocalPower.lean#L31)。

### 初始二阶矩与直线穿越

TeX 第 355–400 行。初始力二阶矩发散。计算完整直线穿越的冲量，验证纵向抵消、横向临界发散与直线接触体积。

证明入口见 [CoulombR12.SingularMoment.conditional\_infinite](CoulombR12/SingularMoment/Tagged.lean#L74)、[CoulombR12.SingularMoment.infinite\_second\_moment](CoulombR12/SingularMoment/Tagged.lean#L115)、[CoulombR12.Straight.passage](CoulombR12/Straight/Impact.lean#L19)。

### 速度导数和单对指数矩

TeX 第 401–425 行。在正密度集上处理对数梯度，利用局部方向锥证明两体积分发散。

证明入口见 [CoulombR12.SingularMoment.irreducible](CoulombR12/SingularMoment/Variance.lean#L97)、[CoulombR12.PairTest.gradient](CoulombR12/PairTest/Score.lean#L27)、[CoulombR12.PairTest.radial](CoulombR12/PairTest/Correction.lean#L23)。

### 全变差与奇异可观测量

TeX 第 426–437 行。通过对称原子对构造全变差小而库仑配对误差不消失的例子，并给出支撑半径为 o(r) 的平滑版本。

证明入口见 [CoulombR12.MarginalExample.pairing](CoulombR12/MarginalExample/Exact.lean#L48)、[CoulombR12.MarginalExample.limits](CoulombR12/MarginalExample/Limits.lean#L42)、[CoulombR12.MarginalExample.smoothed](CoulombR12/MarginalExample/Theorem.lean#L26)。

### 预定曲线的接触体积

TeX 第 438–447 行。给定有界速率曲线，对独立的特征作首次接近的体积与概率估计。预定的曲线与真实相互作用历史分开处理。

证明入口见 [CoulombR12.ContactTube.prescribed](CoulombR12/ContactTube/Flight.lean#L50)、[CoulombR12.ContactTube.by\_density](CoulombR12/ContactTube/Independent.lean#L23)、[CoulombR12.ContactTube.straight](CoulombR12/ContactTube/Independent.lean#L47)。

### 三粒子的测量次序和时间间隔

TeX 第 448–478 行。给出重构、保体积、雅可比绝对值与闭合关系，控制带时间差的积分。

证明入口见 [CoulombR12.IntroChain.reconstruct](CoulombR12/IntroChain/Measurements.lean#L36)、[CoulombR12.IntroChain.volume\_preserved](CoulombR12/IntroChain/Measurements.lean#L46)、[CoulombR12.IntroChain.jacobian](CoulombR12/IntroChain/Jacobian.lean#L21)。

### 缩放至单位时间和还原

TeX 第 625–633 行。分别核对粒子方程、连续场、初始乘积律、三项权重条件、能量、距离与边缘律，重新得到物理时间的结果。

证明入口见 [CoulombR12.Units.scaled\_prob](CoulombR12/Units/Classical.lean#L154)、[CoulombR12.Units.clock\_budget](CoulombR12/Units/Classical.lean#L180)、[CoulombR12.Units.frame\_ode](CoulombR12/Units/Evolution.lean#L59)。

### 逆矩阈值和有限次损失

TeX 第 634–663 行。阈值单调趋零且逆数次幂任意小。在固定多项式下界和有限时差表上，固定次数的乘积共用一个大 N 下限。

证明入口见 [CoulombR12.Returns.Threshold.bad\_probability](CoulombR12/Returns/Restriction.lean#L77)、[CoulombR12.Returns.initial\_restriction](CoulombR12/Returns/Restriction.lean#L116)、[CoulombR12.Returns.Threshold.layers](CoulombR12/Returns/Neighborhood.lean#L67)。

### 弹性出射及端点持续

TeX 第 664–684 行。保留至少一个满足权重条件的出射速度并合并两种次序。时空估计给出 11/8 次幂，持续时间估计后为 3/8。

证明入口见 [CoulombR12.Returns.weights\_out](CoulombR12/Returns/Outgoing.lean#L86)、[CoulombR12.Returns.any\_out](CoulombR12/Returns/Elastic.lean#L18)、[CoulombR12.Returns.weights\_elasticapp](CoulombR12/Returns/Elastic.lean#L55)。

### 两次飞行与给定冲量

TeX 第 720–741 行。在同一初始相位上保留两次访问的限制，先给定外加冲量，再积分两时刻。

证明入口见 [CoulombR12.Returns.two\_flights](CoulombR12/Returns/TwoFlights.lean#L20)、[CoulombR12.Returns.one\_extra](CoulombR12/Returns/TwoFlights.lean#L49)、[CoulombR12.Returns.common\_force](CoulombR12/Returns/TwoFlights.lean#L64)。

### 负时间自由延拓

TeX 第 742–755 行。用自由剪切和反射处理负时刻，保留所需的时差和初始相位限制。

证明入口见 [CoulombR12.Returns.Negative.shear\_scale](CoulombR12/Returns/Negative.lean#L24)、[CoulombR12.Returns.Negative.unshear](CoulombR12/Returns/Negative.lean#L31)、[CoulombR12.Returns.Negative.reflection](CoulombR12/Returns/Negative.lean#L41)。

### 两轮剪枝与拼接常数

TeX 第 3439–3459 行。把正文证明中给出的 18d 也作为显式不等式检查。

证明入口见 [CoulombR12.StampJoin.saved\_card](CoulombR12/StampJoin/Saved.lean#L27)、[CoulombR12.StampJoin.core\_card](CoulombR12/StampJoin/Card.lean#L19)、[CoulombR12.StampJoin.incidences](CoulombR12/StampJoin/Card.lean#L51)。

### 循环边的封顶因子

TeX 第 3460–3478 行。用最大生成森林表示封顶代价，积分表示式给出并与删除的不等式。

证明入口见 [CoulombR3.Section2.kruskal\_maximum](CoulombR3/Section2/TerminalPaper.lean#L42)、[CoulombR3.Section2.kruskal\_spans](CoulombR3/Section2/TerminalPaper.lean#L155)、[CoulombR3.Section2.negLogCap\_eq\_integral](CoulombR3/Section2/Terminal.lean#L1836)。

### 指定末速度的两档处理

TeX 第 6494–6505 行。区分指定冲量的大小，保留速度测试和发射时刻，以统一报价控制树的指定末端。

证明入口见 [CoulombR12.OtherChoice.choose](CoulombR12/OtherChoice/Choice.lean#L220)、[CoulombR12.OtherChoice.physical](CoulombR12/OtherChoice/Speed.lean#L214)、[CoulombR12.OtherChoice.bounds](CoulombR12/OtherChoice/Physical.lean#L214)。

### 无标记回访及自由比较

TeX 第 6506–6535 行。在无标记情形，分离邻接的大权重边。对自由比较保留改换时间、测度保持和相位积分。

证明入口见 [CoulombR12.OtherLarge.weight](CoulombR12/OtherLarge/Bounds.lean#L208)、[CoulombR12.OtherLarge.split](CoulombR12/OtherLarge/Scale.lean#L213)、[CoulombR12.OtherLarge.isolated](CoulombR12/OtherLarge/Isolation.lean#L240)。

### 固定一对相互作用

TeX 第 6536–6572 行。显式实现可测的留力区间及其余量估计，允许前缀在核心内部结束。固定钉点后再进行正负时间比较。

证明入口见 [CoulombR12.RetainedForce.fixed](CoulombR12/RetainedForce/Fixed.lean#L49)、[CoulombR12.RetainedForce.measurable\_test](CoulombR12/RetainedForce/Test.lean#L28)、[CoulombR12.RetainedForce.test\_iff](CoulombR12/RetainedForce/Test.lean#L39)。

### 无标记树的高度分档

TeX 第 6573–6606 行。高峰与低峰分开处理。用已选择的边和各自的发射条件计入试验质量、额外冲量及尺度和。

证明入口见 [CoulombR12.PeakTree.regular](CoulombR12/PeakTree/Cases.lean#L135)、[CoulombR12.PeakTree.exceptional](CoulombR12/PeakTree/Cases.lean#L145)、[CoulombR12.PeakTree.heavy](CoulombR12/PeakTree/Heavy.lean#L132)。

### 树上另有一条大边

TeX 第 6607–6619 行。保留真实钉点速度、方向的选择及占据测试，分别处理低速和有速度增益的项。

证明入口见 [CoulombR12.OtherLarge.strong](CoulombR12/OtherLarge/Strong.lean#L214)、[CoulombR12.OtherLarge.pin\_data](CoulombR12/OtherLarge/Pin.lean#L209)、[CoulombR12.OtherLarge.price](CoulombR12/OtherLarge/Vector.lean#L221)。

### 含圈的无标记规格

TeX 第 6620–6660 行。按两个大权重、全小权重、一个较大权重细分。全小权重删去一边时的补路估计也见 launch:W。

证明入口见 [CoulombR12.CycleEvents.proposition\_twolarge](CoulombR12/CycleEvents/Propositions.lean#L37)、[CoulombR12.CycleEvents.proposition\_nearanglecycle](CoulombR12/CycleEvents/Propositions.lean#L49)、[CoulombR12.CycleTree.two](CoulombR12/CycleTree/Rank.lean#L153)。

### 固定另一边后省去指定弦

TeX 第 6661–6683 行。区分被省去的边与固定作用力所在边，依次处理保留路径、弦的测度和区间测试的总概率。

证明入口见 [CoulombR12.ChordFlight.retained](CoulombR12/ChordFlight/Ring.lean#L85)、[CoulombR12.ChordFlight.linked](CoulombR12/ChordFlight/Fixed.lean#L92)、[CoulombR12.ChordFlight.pair](CoulombR12/ChordFlight/Main.lean#L82)。

### 单圈与双圈的筛选

TeX 第 6684–6704 行。根据圈的秩、大权重特征及可用的指定边选择积分估计。

证明入口见 [CoulombR12.CycleTree.single](CoulombR12/CycleTree/Bill.lean#L180)、[CoulombR12.CycleTree.double](CoulombR12/CycleTree/Bill.lean#L185)、[CoulombR12.CycleTree.available](CoulombR12/CycleTree/Strip.lean#L165)。

### 双弦局部费用与桥

TeX 第 6705–6756 行。桥的空间盒与速度盒分别放宽。原物理费用的核对经文稿的替代主导核和外部损失因子完成。

证明入口见 [CoulombR12.TwoFee.pulse\_eq](CoulombR12/TwoFee/Law.lean#L44)、[CoulombR12.TwoFee.pulse\_law](CoulombR12/TwoFee/Law.lean#L52)、[CoulombR12.TwoFee.Reading.chord\_pair](CoulombR12/TwoFee/Receipt.lean#L65)。

### 低权重补路

TeX 第 7037–7072 行。补路的端点固定。正负时间和所有内部相位均积分。逐对传入停止见证，长度二单用初相位分离，更长的路径允许同一端点。

证明入口见 [CoulombR12.FreeDwell.crudeW](CoulombR12/FreeDwell/Crude.lean#L87)、[CoulombR12.LaunchPrice.alternatives](CoulombR12/LaunchPrice/Joint.lean#L40)、[CoulombR12.PathPair.two](CoulombR12/PathPair/Paid.lean#L64)。

### 有一个较大权重的长跨度圈

TeX 第 7073–7119 行。把其余时刻集中、其余时刻分散且速度小、速度大这三种情形逐项记账。

证明入口见 [CoulombR12.SpanPrices.ordinary\_error](CoulombR12/SpanPrices/Uniform.lean#L22)、[CoulombR12.SpanPrices.nearstar](CoulombR12/SpanPrices/Isolated.lean#L35)、[CoulombR12.SpanPrices.isocost](CoulombR12/SpanPrices/Isolated.lean#L45)。

### 弱偏转的两个邻点

TeX 第 7120–7186 行。正向与反向的误差均按实际测量尺度验证。在固定力比较中核算端点的角度与紧集余量。另列钳制比较所用公式。

证明入口见 [CoulombR12.PhysicalClamp.actual](CoulombR12/PhysicalClamp/Physical.lean#L47)、[CoulombR12.PhysicalClamp.physical](CoulombR12/PhysicalClamp/Physical.lean#L56)、[CoulombR12.AdjacentChange.weight](CoulombR12/AdjacentChange/Measured.lean#L23)。

### 循环测试的合并

TeX 第 7187–7219 行。按共同停止时刻合并各档。总概率估计仍以初始乘积测度计算。

证明入口见 [CoulombR12.CyclePeak.general](CoulombR12/CyclePeak/Rest.lean#L208)、[CoulombR12.CycleCost.offers](CoulombR12/CycleCost/Offers.lean#L91)、[CoulombR12.CycleCost.sufficient](CoulombR12/CycleCost/Offers.lean#L98)。
