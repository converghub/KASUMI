# KASUMI 研究論文と形式証明

三次元の固気液混相流を扱うための研究資料です。各稿は英語で執筆した査読前の研究原稿です。導出・実装・証明・執筆にAIを利用しました。証明した範囲、実験で観測した範囲、先行研究と照合中の主張を分けています。**世界初という優先権は確定していません。** 第15〜20稿では、実際の計算コードから読み戻した値も検査します。各証明の仮定と検査対象は論文ごとに示しています。

## 三次元連成系の一意性と誤差保証

**5つの発熱量と合算エネルギー流束がすべて同じでも、内部の解が変わる例を構成した。** [11成分の反例と熱伝導則による復元](records/validation_limits/README.md)では、任意の実験室系マッハ数と超音速の衝撃波相対マッハ数を独立に指定できる。構成式が未指定の系の限界と、[構成式を補い誤差を保証できる十分条件](examples/coupled_validation.lean)を区別した。[英語原稿](records/validation_limits/manuscript.md)と[カーネル再検査](records/validation_limits/audit.txt)を収録した。

[CAEの117件](../kasumi-cae/evidence/refined/README.md)では、初回の未達43件と格子上限エラー1件に対して、物理入力と判定基準を保って再計算した。数値判定の1,318個の不等式は連続体の証明と別にLeanで検査できる。

## 固体の加速、界面の初期条件と水面への反作用

**計算から省いた空間方向を含めて、変形と加熱の誤差を評価しました。** [第117〜128節](output/pdf/free_result.pdf#page=117)では、共通の配置を使う材料モデルで[連続解への収束](examples/medium_tail_galerkin.lean)と、[試行軌道から誤差を抑える条件](examples/medium_tail_certificate.lean)を証明しました。[統合定理](examples/spatial_result.lean)は、局所体積比がゼロに近づく領域の広さに条件を置いて、追加の圧縮応力を使わずに任意の有限時間を扱います。[8条件のCAE記録](records/spatial_result/spatial.html)と[120定理の範囲・再現手順](records/spatial_result/README.md)を掲載しています。

**三次元の材料運動を指定時刻まで継続できる必要十分条件を証明しました。** [第105〜116節](output/pdf/free_result.pdf#page=105)では、任意の許容初期状態から、つぶれを防ぐ応力を徐々に取り除くときの[局所体積比の下限](examples/medium_gc_separation.lean#L48)を使います。各点での体積密度の上極限が正となる場合などでは[補助エネルギーの有界性とも同値](examples/free_result.lean#L702)です。共通材料写像と強圧的な慣性を持つ試験方程式が対象です。

[三次元の計算記録](records/free_result/affine.html)では、標準例の終点で5種類の熱の全10組を誤差込みで順位付けできます。[成分別の評価と順序の証明](examples/heat_order.lean)を、[区間計算と仮定](records/free_result/README.md#三次元の変形を継続できる条件)に結びました。数値計算の保証はアフィン9自由度に対するものです。

**一度だけ一致する条件と、何度も一致し得る条件を分けました。** [第93〜104節](output/pdf/free_result.pdf#page=93)では気体の断熱変化を差し引いたエネルギーと、実際の累積発熱を比較します。[外圧を運動に合わせた円筒](examples/free_result.lean#L661)では、初期を除く一致時刻から体積の減少率が一意に決まり、任意の気体セル数で最大圧力誤差を計算できます。[一定発熱率で二次関数の体積履歴を持つ $n$ 粒子](examples/medium_rv_capacity.lean#L9)では一致回数の上限が $2n-1$ 回であり、任意の正整数 $n$ で達成できます。[逆算と零点の比較画面](records/free_result/rebound.html)では、別の外圧パルスを与えた8〜256セルの実験も比較できます。

**発熱後の圧縮・膨張が、状態から逆算した熱量に及ぼす影響を証明しました。** [第81〜92節](output/pdf/free_result.pdf#page=81)で、[膨張する円筒の格子誤差](examples/free_result.lean#L595)、[平面衝撃波を通る渦と熱の集中](examples/free_result.lean#L636)、[8セルのパルス実験で誤差が反転する時刻](records/free_result/README.md#発熱の履歴と時刻補間の誤差)を扱います。これらは異なる条件の解です。

**外圧を先に指定し、有限個の気体セルと連続体の液体・固体が双方向に作用する円筒モデルで、全時刻の状態軌道の存在と一意性を証明しました。** [外圧の変化を比較](records/free_result/feedback.html)すると、同じ静止状態から気液面の動きと気体内部の圧力が分かれます。[第74〜80節](output/pdf/free_result.pdf#page=74)で任意の連続微分可能な外圧への[大域解](examples/free_result.lean#L555)と、指定パルスへの[半径・5熱の上限](records/free_result/README.md#外圧と気体の相互作用)を示します。気体体積粘性をモデル化した計算で、このパルスに対する気体の連続極限と一般の衝撃波問題は未証明です。

**相対マッハ数が1を超える任意の入射条件で、円筒状の衝撃波・液層・せん断変形する固体を接続しました。** [断面と応力計の位置を操作する](records/free_result/annulus.html)と、液体の抵抗熱と粘性熱を分けるときの最悪誤差が変わります。[最適な測定位置](examples/free_result.lean#L521)と、[マッハ2の保存値9個に対する保証](examples/free_result.lean#L533)をLeanで証明しました。[統合論文 第64〜73節](output/pdf/free_result.pdf#page=64) · [仮定・数値・残課題](records/free_result/README.md#円筒衝撃波と加熱の識別)

**加速する衝撃波から、液面と変形する棒まで一つの解でつなぎました。** [時間と観測点を動かす](records/free_result/driven.html)と、気体の圧力分布、渦度、棒の圧縮と熱量を追えます。[第55〜63節](output/pdf/free_result.pdf#page=55)では、相対法線マッハ数が1を超える任意の入力に対する[整合解の存在と下流の一意性](examples/free_result.lean#L464)、[マッハ2での場と5項の熱の誤差上限](examples/free_result.lean#L476)を証明しました。平面対称の軸方向運動と移流される横速度、設計した初期応力と構成係数を用います。[日本語解説と保証範囲](records/free_result/README.md#加速する衝撃波と変形する棒)

**熱から仕事を受け取った固体が波を送り、衝撃波と水面を動かす平面三層解を構成しました。** [同じ計算の断面と5項の発熱](records/reaction_result/echo.html)では駆動の有無を比較できます。[統合定理](examples/reaction_result.lean#L326)と[誤差評価](records/reaction_result/README.md#格子から全粒子の誤差を評価する)は時刻1までの単一衝撃波を対象にしています。

**熱で水面と固体を動かすと、直接波と分裂波で水面の高低が逆転します。** [Leanの統合定理](examples/reaction_result.lean#L296)では、分岐ごとに異なる熱帰還係数を許しても成立します。[水面の測定値を試す](records/reaction_result/thermal.html#order)と、誤差を含めてどちらの波が候補に残るか分かります。[5項の熱・圧力仕事と位置の誤差評価](records/reaction_result/README.md#圧力仕事で水面の高低が逆転する)は平面三層の基準波に法線運動を一つ加えたモデルです。

**圧力仕事を止めた比較では、衝撃波を横切る渦度が、加熱によってどれだけ変化するかを計算できます。** [熱の反作用を比較する画面](records/reaction_result/thermal.html)と[変形後の三次元格子](records/reaction_result/thermal.vtk)では、気体・水・固体の三層が運動量を受け渡し、5項の発熱が共通の緩和率を変えます。指定した初期波と時刻1/16では、熱の反作用を有効にすると衝撃波の両側で渦度の絶対値が必ず増えることをLeanで証明しました。[証明の条件と数値の読み方](records/reaction_result/README.md#加熱は渦度をどう変えるか)を併記しています。法線方向の波を指定した場合の結果です。

**水のせん断が固体を加速し、反射波が戻る薄層解で、衝撃波を横切る渦度の跳びと5項の散逸を証明しました。** [同じ解の比較](records/reaction_result/README.md#衝撃波が渦度を横切るときの5項の収支)では、指定した初期波を128分割以上で補間すると、直接波と分裂波全域の差を5項ごとに誤差込みで判定できます。[ブラウザー用の三次元表示](records/reaction_result/antiplane.html)、[変形格子の表示データ](records/reaction_result/antiplane.vtk)と[区間計算](records/reaction_result/antiplane.json)を収録しています。横2方向に一様な異方性モデルでの結果です。

**同じ初期値から異なる水面が生じる固気液連成の平面弱解を構成しました。** 圧縮した固体の波の分かれ方で水の渦度、衝撃波到達時刻、気液界面の運動、力学的散逸が変わります。[水面の共通予測と観測による判定](records/reaction_result/README.md#圧縮固体の波と水面からの判定)では、この解族の最小最悪誤差をLeanで証明し、CAEに接続しました。

**気体の衝撃波が水を通って固体を動かし、反射波が気液界面に戻るまでの平面弱解を構成しました。** 接触速度と二つの圧縮波は各界面で一意に定まり、固体の剛性を高めると接触圧が上がり速度が下がります。[再現例](records/reaction_result/README.md#固体に当たって戻る衝撃波)では両界面の圧力区間の端点までLeanで検査しました。場の誤差は通過率をそろえて評価します。

**三次元の水槽では元の初期状態から全36段の誤差を伝播し、5種類の累積発熱すべての下限が正です。** [全段の区間](records/reaction_result/orbit.json)は同じ格子と時間刻みの厳密離散軌道を対象にしています。平面波の連続体解と水槽は別のモデルです。

**任意の初速度から滑らかに始まる解を保証することはできません。** 共通物質写像のモデルで、幾何条件を満たす曲面ごとに初期応力の変化率に必要な条件を導きました。有限個の格子点すべてと界面全体で初速度が一致する2つの初期値のうち、一方だけが滑らかに始まる解を持つ例を構成しました。三相立方体の二次せん断を含む初速族では存在期間と一意性を証明し、[四つの速度測定による適合性検査](records/reaction_result/README.md#参照解を用いない初速度の検査)を CAE に実装しました。

**変形固体の非対角せん断弾性だけを切り替え、気体の回転・水面変位・入口圧力・5種類の発熱率が変化することを三次元の同じ計算から検査しました。** 時刻1の位置・速度・熱を固定して、4種類の時間刻みでそれぞれ1段を比較しました。入口圧力差は刻みとともに急減します。連続体では、固定した配置で二乗可積分な加速度場が一意に存在する必要十分条件を示しました。一般の時間発展と連続体の全時空誤差は未証明です。

[論文 全56ページ](output/pdf/reaction_result.pdf) · [日本語の解説と再現手順](records/reaction_result/README.md) · [Lean の統合定理](examples/reaction_result.lean) · [三次元の場](records/reaction_result/fields.vtk) · [36段の検算結果](records/reaction_result/summary.json)

## 三次元の自由界面と変形固体

**水槽の各点で体積が変わっても、有限時刻で潰れない条件を証明しました。** [圧縮・せん断と5種類の熱を表示](records/free_result/swell.html)し、[第46〜54節](records/free_result/README.md#局所圧縮と5種類の加熱)で、13変数への帰着、丸めた数値と連続解の誤差、別の定速気体衝撃波における渦度比からの加熱率の復元を示しました。水槽の総体積は一定です。第55節からは別の平面配置で下流の空間構造を解きます。

**無限次元でも、物質の質量だけで全時間の一意解を持つ条件を証明しました。** [統合論文の第36〜45節](output/pdf/free_result.pdf#page=36)では、許される圧縮荷重を質量作用素の像で判定し、追加慣性をゼロにした極限、全物質点の位置・速度・勾配の誤差を評価します。[横運動の有無を比較](records/free_result/mixed.html)すると、マッハ数2の実証例で5項の加熱がどれだけ変わるか確認できます。[大域解の仮定と検証範囲](records/free_result/README.md#追加慣性なしで無限個の流体モードを動かす)は体積を保存する物質写像と入口圧縮のモデルに対応します。

**通常の物質質量だけで解が成立する条件を証明しました。** [水面の反転と5つの加熱量を比較](records/free_result/duo.html)できます。[第29〜35節](records/free_result/README.md#追加慣性を外せる条件と水面の反転)では、固定した滑らかな変位表現で、初期圧縮マッハ数を指定した近傍の全ての荷重に解がある条件を示しました。二自由度の数値例では追加慣性ゼロを含む4条件を独立検査しました。

**連続時間の解が続く条件を正則化モデルで証明しました。** [水中の球と水面の応答](records/free_result/medium.html)では、球のせん断剛性だけを変え、同じ水面上の点と5つの加熱項を追えます。[第23〜28節の解説](records/free_result/README.md#正則化した連続体の加速と継続)に、一般の許容初期状態での局所解、三角行列の形の変形勾配を保つ場合の全時間解、数値結果を囲む条件をまとめました。空間微分を制御するため、通常の慣性にヒルベルト空間の内積を加えています。

**固体の剛性だけを変えると、固体と接していない水面の変位も変わりました。** [三次元の計算を再生する](records/free_result/sweep.html)と、渦、入口での圧縮、5種類の発熱と計算誤差を同時に確認できます。[第17〜22節の解説](records/free_result/README.md#共有四面体格子で固体を加速させる)では、更新順を指定した有限格子の解の存在・一意性と全材料点での補間誤差を扱います。

**軸方向の伸びが横方向の2倍で、現行の固体則は強楕円性を失います。** [そのとき格子に何が見えるか](records/free_result/material.html)を調べ、3次元の全方向での最小係数、追加測定の識別条件、強制運動の安定性の限界を導きました。4次同次の弾性項を持つ改良候補では、速度・変形勾配・行列式の積分値とエネルギー上限から、[セル内部の重み付き誤差を挟む定理と上限の達成例](records/free_result/README.md#伸長による不安定化と誤差保証)を証明しました。

**表面の接触をどこまで許すかで、解が存在する期間が変わります。** 共通圧力の三次元モデルで初速度勾配に近傍条件を課し、加速を許した候補の中で存在期間と一意性を証明しました。初期の面間距離が2の二箱がそれぞれ速さ $U$ で向かい合うとき、一つの位置で速度が一つに決まる解の条件は $TU<1$ です。表面の接触を許し、接触を越えるときに両面中心で時空間 $C^1$ を要求すると $TU\le1$ です。一般のせん断弾性、衝撃波、熱を同時に含む存在・一意性は未解決です。

[統合報告 全128ページ](output/pdf/free_result.pdf) · [証明の仮定と再現](records/free_result/README.md) · [二重せん断の格子と接触判定](records/free_result/horizon.html) · [主定理](examples/free_result.lean#L104) · [CAEの有理数出力をLeanで照合](examples/horizon_snapshot.lean) · [カーネル再検査記録](records/free_result/audit.txt)

## 連続体の存在・一意性と、格子からの誤差保証

**同じ初期・境界条件と8項の収支でも、解が二つ存在し得ます。** 三相の連成式について、指定した候補の範囲で解の存在・一意性・全解の誤差上限を特徴付ける条件を証明しました。力学を固定した非線形の三相熱交換では、初期値と交換則から解を構成し、壁条件の必要十分性まで証明しました。

[統合報告 全6ページ](output/pdf/continuum_result.pdf) · [日本語の説明と適用条件](records/continuum_result/README.md) · [Lean の宣言一覧](records/continuum_result/claims.tsv) · [三次元水槽の再現手順](records/grid_solution/README.md)

三次元水槽の96ステップで格子上の8項の区間を確認できます。一般の自由界面・変形固体まで含む連続体の場全体に数値上限を付けるには、候補の被覆と界面の移動、加熱の再構成について追加の評価が必要です。格子で確かめた範囲は `python3 -B examples/continuum_budget.py` で表示できます。

## 三次元の場に誤差上限を付ける

[第43稿](records/evolve/README.md)では、三相の熱交換則から、解が一意になる初期値の必要十分条件を導きました。[材料格子の例](records/evolve/grid.csv)を `python3 -B verify_evolve.py records/evolve/grid.csv` で検査すると、せん断で移動するセルの内部まで全成分のエネルギーと交換率の誤差を抑える証明を生成し、Leanで再検査します。準備は[証明を調べる](#証明を調べる)を参照してください。

[界面の位置で速度が変わる系](examples/evolve_feedback.lean#L340)では、任意の初期集合で有限時間の運動が一意に決まり、[無圧の質量・運動量・運動エネルギーの弱形式](examples/evolve_feedback.lean#L1050)を満たします。[三次元の数値例](examples/evolve_feedback.lean#L596)では、初期境界が原点を含み所定の半空間に入る場合、全点の位置・速度・界面位置の誤差は無次元で1/2000以下です。これは物質面を保つ特定の運動則に対する結果です。一般の衝撃波・相変化・応力連成を含む場全体の保証は未解決です。

[第44稿](records/kinetic/README.md)は、位置と速度を同時に観測する積分方程式から、第43稿の無圧モデルの運動を復元します。物質の有無を体積の支持集合で定めて境界までの距離を測ると、任意のコンパクトな初期集合で支持集合とその上の速度が一意に決まります。境界の点群を使う場合の誤差評価と、特定の初期境界で一様誤差を1/23,000,000に抑える多項式を証明しました。箱の例は `python3 -B examples/kinetic.py -- 1 0 0 1/2` で試せます。

[第45稿](records/euler/README.md)では、三次元の無圧せん断流で、質量・運動量の弱形式と運動エネルギー不等式から、物質のある領域と速度を復元します。境界の位置と平均速度を通じて有限個の相が連成する場合の存在・一意性と、領域のずれを含む全空間の運動量誤差を扱います。

[第46稿](records/exchange/README.md)では、三相の力学を固定し、同じ連続な熱交換則と初期・壁条件で異なる二解が51式をすべて満たす例を示します。指定した交換則の範囲で、全候補に共通するエネルギーと交換率の最良の上下限を求めました。一意解がある場合でも、残差が小さいままエネルギー誤差が大きくなる例を `python3 -B examples/exchange.py 1/4000000` で試せます。

[第47稿](records/validation/README.md)では、参照解を使わずに、計算した場の近くに解が一つだけあることを保証する[十分条件](examples/validation.lean#L1060)を証明しました。衝撃波の位置ずれを体積で見積もり、場の誤差と5種類の加熱、空間・時間・反復停止の誤差を同じ解について評価します。適用には、更新の安定性と各方程式の残差などを候補の範囲全体で確かめる必要があります。

[第48稿](records/onset/README.md)では、同じ初期・側面データ、正の温度とエントロピー生成、5種類の加熱がそろっても、固体から液体へ移る熱量を一意に決められない例を証明しました。力学を指定したこの解族では、終端のエントロピー密度を空間全体で測れば過去の各相を復元でき、観測誤差に応じた[最小の最悪誤差](examples/onset.lean#L370)も求まります。

[第49稿](records/drive_report/README.md)では、平面衝撃波の読みから、波の強さと加熱量を同時に推定します。三次元の箱で圧力分布を推定する例では、流れとして実現できる一つの解を選ぶと、最小の最悪二乗誤差が14/3から49/8に増えます。[有理数で計算](examples/drive_window.py)し、上下限を検査できます。

[第50稿](records/transport_report/README.md)では、移動衝撃波を含む流れで、液体と固体のエネルギー・熱移動率を一つの物理解でどこまで再現できるかを証明しました。熱交換則が特異な場合、残差ゼロでも数値セル境界に残る角のため、誤差ゼロを保証できません。[有理数の判定器](examples/transport.py)で、指定した許容値が両方とも十分かを検査できます。

[第51稿](records/selection_report/README.md)では、力学場を固定した移動衝撃波の中で、連続な温度をもつ分布解をすべて分類しました。熱交換則を少しずつ変え、各段階で解を一意にしても、極限ではその全てが現れます。第50稿で滑らかな解が再現できなかった角も、この極限に含まれます。

[第52稿](records/power_report/README.md)では、移動衝撃波を含む流れの終端のエントロピー場から、途中の熱移動率と比内部エネルギーの誤差をどこまで抑えられるかを証明しました。観測と一致する一つの解を返すには、個別に推定した場合のちょうど2倍の許容値が必要です。[判定器](examples/power.py)は終端だけの検査で足りるかを調べ、不十分なら見落とす時刻を返します。

[第53稿](records/wave_report/README.md)では、三次元の移動衝撃波の強度を一つの信号から復元し、熱収支8項と11成分の状態場に同時に誤差上限を与えました。衝撃波の前後を取り違える時空体積の最小値も求め、実験室マッハ数が0なら調和平均の強度が最適になることを示しました。[有理数の計算器](examples/wave.py)で各時刻の上限も計算できます。

[第54稿](records/quad_report/README.md)の[計算器](examples/quad.py)は、移動衝撃波の観測から5種類の加熱と3つの差の積分値を求め、波の強度を含めた合計誤差と、各時刻の場の誤差を保証します。非負の発熱量を保つ丸め方と、別の積分法で動く界面の位置誤差を計上する方法も示しました。

## 加熱の分離を実際に試す

[第42稿](records/general/README.md)では、[動く複数の曲面に対する成分別17式と熱収支](examples/general_mask.lean#L980)を証明しました。[全11成分を結んだ三次元解](examples/general_link.lean#L754)でも、6種類の合算流束が時空全体で一致したまま、流体と固体の発熱の配分が変わります。[日英デモ](examples/general.html)では、追加測定の時刻・位置・精度を変え、判別できない二つの解と最良の誤差上限を確認できます。[計算ツール](examples/general_report.py)は、測定表から報告総和に一致する推定値と、各項の最悪誤差を検査するLean証明を出力します。観測区間が真値を含むことは入力条件です。

[CAEの例題](../kasumi-cae/README.md#三相衝撃と測定の復元)で熱積分と計算結果をCSVに保存し、元の流れ場を渡さずに読み直せます。最初に[第40稿](records/hull/README.md)の3行の測定表を試すと、数値3項の相殺と各項の誤差上限を確認できます。5種類の物理的な加熱も求めるときは、[第36稿](records/survey/README.md)の混合方式か[第37稿](records/optics/README.md)の熱積分を使います。[第41稿](records/adaptive/README.md)は測定前に決める回数と精度を扱います。

[第30稿](records/cylinder/README.md)と[第34稿](records/realization/README.md)の曲面をもつ解族では、実験室系のマッハ数を0以上に選べます。衝撃波に対する上流法線マッハ数は1を超えます。証明したのは所定の形状、構成則、安定条件下の解と、対応する比較計算の収支です。一般の三次元初期境界値問題の存在・一意性、任意形状の自由界面や変形固体への適用、場全体の総誤差保証は未解決です。

## 論文

[第1〜24稿の日本語案内](output/guide/index.html)をブラウザーで開けます。第25稿以降は下の一覧から各論文と解説を直接開いてください。左の一覧から1本を選ぶと、その問い、答え、日本語の説明を書き込んだ図、要点、あてはまる範囲が大きく出ます。「くわしい解説」では、数式を組んだ日本語の解説を読めます。KASUMI CAE では、左のメニューの「論文を読む」から同じページが開きます。

| 番号 | 研究上の問い | 原稿と証明 |
|---|---|---|
| 01 | 衝撃波加熱と誤差を同時に推定するとき、収支と実現可能性を保つために精度をどれだけ譲る必要があるか | [英語論文](output/pdf/pressure.pdf) · [編集用原稿](papers/pressure.typ) · [日本語要旨](records/pressure/README.md) · [圧力帯ごとの最良定数](proofs/formal/BoxUniversal.lean) · [六成分の定理](proofs/formal/BoxSix.lean) · [数値例を実行](records/ledger/README.md) |
| 02 | どの圧力測定を残せばよいか。5次と6次の境界と、実現できる報告に限るときの最適誤差を求める | [英語論文](output/pdf/condition.pdf) · [編集用原稿](papers/condition.typ) · [日本語要旨と実行例](records/condition/README.md) · [Lean の対応表](records/condition/claims.tsv) · [観測と両立する圧力列を要求する場合](records/centers/README.md) |
| 03 | 圧力計に許す誤差幅をどこまで広げられるか。任意次数のモニック多項式で最良となる範囲と境界を求める | [英語論文](output/pdf/finite-width.pdf) · [編集用原稿](papers/finite-width.typ) · [日本語要旨と実行例](records/finite-width/README.md) · [Lean の対応表](records/finite-width/claims.tsv) |
| 04 | 渦度が変わる衝撃波を二つの積分量で観測するとき、校正の不確かさで最小誤差がなぜ跳ぶか | [英語論文](output/pdf/interaction.pdf) · [編集用原稿](papers/interaction.typ) · [日本語要旨と実行例](records/interaction/README.md) · [Lean の対応表](records/interaction/claims.tsv) · [校正幅を動かす図](examples/interaction/cascade_interaction_demo.html) |
| 05 | 圧力計の読値が許す両端を使って、べき和の最悪誤差をどこまで下げられるか | [英語論文](output/pdf/endpoint-response.pdf) · [編集用原稿](papers/endpoint-response.typ) · [日本語要旨と実行例](records/endpoint-response/README.md) · [Lean の対応表](records/endpoint-response/claims.tsv) |
| 06 | 同じ観測・同じ正次数で、空間離散後のエネルギー増分の計算区間をどれだけ狭められるか | [英語論文](output/pdf/hybrid.pdf) · [編集用原稿](papers/hybrid.typ) · [日本語要旨と実行例](records/hybrid/README.md) · [Lean の対応表](records/hybrid/claims.tsv) |
| 07 | 三次のべき和を復元するとき、どの読取誤差幅でも最適な低次補正を選べるか | [英語論文](output/pdf/cubic-window.pdf) · [編集用原稿](papers/cubic-window.typ) · [日本語要旨と実行例](records/cubic-window/README.md) · [Lean の対応表](records/cubic-window/claims.tsv) |
| 08 | 圧力計と区画の対応を失ったとき、整合する圧力列すべてを元の順位条件いくつで保存できるか | [英語論文](output/pdf/raw-rank.pdf) · [編集用原稿](papers/raw-rank.typ) · [日本語要旨と実行例](records/raw-rank/README.md) · [Lean の対応表](records/raw-rank/claims.tsv) |
| 09 | 三つの圧力の和と二乗和が正確なら、中央値一つだけで三次モーメントの最小最大誤差に届くか | [英語論文](output/pdf/median.pdf) · [編集用原稿](papers/median.typ) · [日本語要旨と実行例](records/median/README.md) · [Lean の対応表](records/median/claims.tsv) |
| 10 | 三つの圧力読値または中央値だけから、六成分の保証に必要な計器精度を測定前に決められるか | [英語論文](output/pdf/median-heat.pdf) · [編集用原稿](papers/median-heat.typ) · [日本語要旨と実行例](records/median-heat/README.md) · [Lean の対応表](records/median-heat/claims.tsv) |
| 11 | 連続の式を満たす面流束から、保存された圧力仕事の誤差の向きまで判定できるか | [英語論文](output/pdf/pressure-correction.pdf) · [編集用原稿](papers/pressure-correction.typ) · [日本語要旨と実行例](records/pressure-correction/README.md) · [Lean の対応表](records/pressure-correction/claims.tsv) · [速度予測との連成](records/face-fusion/README.md) · [三次元格子の検算](examples/pressure-correction/README.md) |
| 12 | 対応の分からない圧力区間で、実現可能な積は何か所で途切れるか | [英語論文](output/pdf/window.pdf) · [編集用原稿](papers/window.typ) · [日本語要旨と実行例](records/window/README.md) · [Lean の対応表](records/window/claims.tsv) |
| 13 | 最初の N−1 個のべき和が正確なとき、どの順位の圧力を残せばあらゆる対称な判断ができるか | [英語論文](output/pdf/interior-rank.pdf) · [編集用原稿](papers/interior-rank.typ) · [日本語要旨と実行例](records/interior-rank/README.md) · [Lean の対応表](records/interior-rank/claims.tsv) |
| 14 | 正定値でも圧力補正が止まる条件と、共通のクリロフ解法 | [英語論文](output/pdf/scaled-pressure.pdf) · [編集用原稿](papers/scaled-pressure.typ) · [日本語要旨と実行例](records/scaled-pressure/README.md) · [Lean の対応表](records/scaled-pressure/claims.tsv) · [再現試験](examples/scaled-pressure/README.md) |
| 15 | 規則配置した27,648個の固定物体を、各点につき一つの候補だけで判定できるか | [英語論文](output/pdf/folded-wall.pdf) · [編集用原稿](papers/folded-wall.typ) · [日本語要旨と実行例](records/folded-wall/README.md) · [Lean の対応表](records/folded-wall/claims.tsv) |
| 16 | 固定壁のある格子で、保存後の速度と運動エネルギーの誤差を一緒に囲めるか | [英語論文](output/pdf/wall-ledger.pdf) · [編集用原稿](papers/wall-ledger.typ) · [日本語要旨と実行例](records/wall-ledger/README.md) · [Lean の対応表](records/wall-ledger/claims.tsv) · [検査器](examples/wall-ledger) |
| 17 | 気液の体積率の切り詰めで最大いくら水が失われるか。100万体と209万体で何を検査したか | [英語論文](output/pdf/many-body.pdf) · [編集用原稿](papers/many-body.typ) · [日本語要旨と実行例](records/many-body/README.md) · [Lean の対応表](records/many-body/claims.tsv) |
| 18 | 丸め後の力積をどの支持点で受け入れるか。共役勾配法の終了回数と速度誤差の上限はどう決まるか | [英語論文](output/pdf/marker-rule.pdf) · [編集用原稿](papers/marker-rule.typ) · [日本語要旨と実行例](records/marker-rule/README.md) · [Lean の対応表](records/marker-rule/claims.tsv) · [三次元有理数例](examples/marker-rule) |
| 19 | 流量誤差も残差の偏りも改善したのに、なぜ抗力の一項の最終丸めを失うか | [英語論文](output/pdf/force-write.pdf) · [編集用原稿](papers/force-write.typ) · [日本語要旨と実行例](records/force-write/README.md) · [Lean の対応表](records/force-write/claims.tsv) · [先行研究](records/force-write/prior-art.md) |
| 20 | 曲面格子の輸送速度を補正すると、反力と出口逆流量はどこまで変わるか | [英語論文](output/pdf/simplex.pdf) · [編集用原稿](papers/simplex.typ) · [日本語要旨と実行例](records/simplex/README.md) · [Lean の対応表](records/simplex/claims.tsv) · [逆流量の検算](../kasumi-cae/solvers/outlet_projection.py) |
| 21 | 三相の初期状態と全エネルギーを知っても摩擦熱が決まらないとき、速度差の測定でどこまで誤差を縮められるか | [英語論文](output/pdf/continuum.pdf) · [編集用原稿](papers/continuum.typ) · [日本語要旨と計算例](records/continuum/README.md) · [衝撃波を含む主定理](proofs/formal/BridgeMain.lean#L40) · [Lean の対応表](records/continuum/claims.tsv) |
| 22 | 摩擦熱の予測に必要な測定は何回か。観測が1回足りないとき、全予測時刻に共通する最悪の2解を構成する | [英語論文](output/pdf/thermal.pdf) · [編集用原稿](papers/thermal.typ) · [日本語要旨と検証手順](records/thermal/README.md) · [日英デモ](examples/thermal.html) · [Lean の対応表](records/thermal/claims.tsv) |
| 23 | 緩和率もモード数も不明なとき、どこまで先の摩擦熱を予測できるか | [英語論文](output/pdf/free.pdf) · [編集用原稿](papers/free.typ) · [日本語解説と計算例](records/free/README.md) · [65相のデモ](examples/free.html) · [観測値からの予測](examples/heat_interval.py) · [65相の反例](examples/late_pair.lean#L94) · [Lean の対応表](records/free/claims.tsv) |
| 24 | 5種類の積算熱と衝撃面の発熱率から渦度は決まるか。全相が熱交換する解と、温度計1点の最良誤差 | [英語論文](output/pdf/coupled.pdf) · [編集用原稿](papers/coupled.typ) · [日本語解説と実行例](records/coupled/README.md) · [日英デモ](examples/coupled.html) · [連成解の構成](proofs/formal/CoupledExchange.lean) · [8項の誤差保証](examples/coupled_certificate.lean) · [Lean の対応表](records/coupled/claims.tsv) |
| 25 | 液層の両側で圧縮や解放が起きたとき、どの熱流束を追加で測れば5種類の加熱と3種類の誤差が決まるか | [英語論文](output/pdf/impact.pdf) · [編集用原稿](papers/impact.typ) · [日本語解説と検証手順](records/impact/README.md) · [Lean の対応表](records/impact/claims.tsv) |
| 26 | 衝撃波の加熱量は圧力と温度の測定からどこまで絞れるか | [英語論文](output/pdf/caloric.pdf) · [編集用原稿](papers/caloric.typ) · [日本語解説と検証手順](records/caloric/README.md) · [Lean の対応表](records/caloric/claims.tsv) |
| 27 | 上流圧力が欠けても、法線速度の低下量から衝撃加熱率の範囲をどこまで求められるか | [英語論文](output/pdf/flux.pdf) · [編集用原稿](papers/flux.typ) · [日本語解説と検証手順](records/flux/README.md) · [Lean の対応表](records/flux/claims.tsv) |
| 28 | 弾性固体の渦度から衝撃波による加熱をどこまで特定できるか | [英語論文](output/pdf/diffuse.pdf) · [編集用原稿](papers/diffuse.typ) · [日本語解説と検証手順](records/diffuse/README.md) · [Lean の対応表](records/diffuse/claims.tsv) |
| 29 | 三次元の固気液連成流で衝撃波発熱と固体の剛性を見分けられるか | [英語論文](output/pdf/atlas.pdf) · [編集用原稿](papers/atlas.typ) · [日本語解説と検証手順](records/atlas/README.md) · [Lean の対応表](records/atlas/claims.tsv) |
| 30 | 移動する円筒面で表面張力の仕事と衝撃波による発熱をどう分けるか | [英語論文](output/pdf/cylinder.pdf) · [編集用原稿](papers/cylinder.typ) · [日本語解説と検証手順](records/cylinder/README.md) · [Lean の対応表](records/cylinder/claims.tsv) |
| 31 | 五つの観測窓で加熱と数値誤差をどこまで見分けられるか | [英語論文](output/pdf/aperture.pdf) · [編集用原稿](papers/aperture.typ) · [日本語解説と検証手順](records/aperture/README.md) · [Lean の対応表](records/aperture/claims.tsv) |
| 32 | 物性値が一部しか分からないとき、衝撃波による発熱をどこまで復元できるか | [英語論文](output/pdf/recovery.pdf) · [編集用原稿](papers/recovery.typ) · [日本語解説と検証手順](records/recovery/README.md) · [Lean の対応表](records/recovery/claims.tsv) |
| 33 | 衝撃加熱の許容範囲を保ったまま、観測記録を4件まで減らせるか | [英語論文](output/pdf/observatory.pdf) · [編集用原稿](papers/observatory.typ) · [日本語解説と検証手順](records/observatory/README.md) · [Lean の対応表](records/observatory/claims.tsv) |
| 34 | 同じ解で実現できる5種類の発熱量と衝撃加熱の内訳はどこまで指定できるか | [英語論文](output/pdf/realization.pdf) · [編集用原稿](papers/realization.typ) · [日本語解説と検証手順](records/realization/README.md) · [Lean の対応表](records/realization/claims.tsv) |
| 35 | 複数の試験で同じ材料定数を使えるか。有限個の試験から無限列に移ると何が変わるか | [英語論文](output/pdf/ensemble.pdf) · [編集用原稿](papers/ensemble.typ) · [日本語解説と検証手順](records/ensemble/README.md) · [Lean の対応表](records/ensemble/claims.tsv) |
| 36 | 熱積分2回と比較計算3回から、5種類の加熱と3種類の数値誤差をどう復元するか | [英語論文](output/pdf/survey.pdf) · [編集用原稿](papers/survey.typ) · [日本語解説と検証手順](records/survey/README.md) · [Lean の対応表](records/survey/claims.tsv) |
| 37 | 比較計算を使わず、熱を測るスリットだけで最良の誤差に達する条件は何か | [英語論文](output/pdf/optics.pdf) · [編集用原稿](papers/optics.typ) · [日本語解説と検証手順](records/optics/README.md) · [Lean の対応表](records/optics/claims.tsv) |
| 38 | 数値誤差がほぼ打ち消し合うとき、増分の符号をどう確定するか | [英語論文](output/pdf/gridbox.pdf) · [編集用原稿](papers/gridbox.typ) · [日本語解説と検証手順](records/gridbox/README.md) · [Lean の対応表](records/gridbox/claims.tsv) |
| 39 | 許容集合が端点を含まなくても、誤差上限が最良かを有理数で検査できるか | [英語論文](output/pdf/price.pdf) · [編集用原稿](papers/price.typ) · [日本語解説と検証手順](records/price/README.md) · [Lean の対応表](records/price/claims.tsv) |
| 40 | ほぼゼロの合計から時間離散化による加熱を見分け、保存後の推定誤差を上下から挟めるか | [英語論文](output/pdf/hull.pdf) · [編集用原稿](papers/hull.typ) · [日本語解説と検証手順](records/hull/README.md) · [Lean の対応表](records/hull/claims.tsv) |
| 41 | 観測誤差の小ささに頼らず、全格子の出力を知る場合と同じ最悪誤差を5回で達成できるか | [英語論文](output/pdf/adaptive.pdf) · [編集用原稿](papers/adaptive.typ) · [日本語解説と検証手順](records/adaptive/README.md) · [Lean の対応表](records/adaptive/claims.tsv) |
| 42 | 混合物の流束をすべて合算して観測すると、何が区別できず、どの精度まで復元できるか | [英語論文](output/pdf/general.pdf) · [編集用原稿](papers/general.typ) · [日本語解説と検証手順](records/general/README.md) · [Lean の対応表](records/general/claims.tsv) · [追加の解族と数値例](records/general/examples.tsv) |
| 43 | 三次元で初期値や観測から何が一意に決まり、移動する界面と場の誤差をどこまで抑えられるか | [英語論文](output/pdf/evolve.pdf) · [編集用原稿](papers/evolve.typ) · [日本語解説と検証手順](records/evolve/README.md) · [Lean の対応表](records/evolve/claims.tsv) · [格子・せん断・境界の証明](records/evolve/examples.tsv) |
| 44 | 積分に寄与しない一点が力と運動を変えるとき、何を境界とすれば解が一意に決まるか | [英語論文](output/pdf/kinetic.pdf) · [編集用原稿](papers/kinetic.typ) · [日本語解説と検証手順](records/kinetic/README.md) · [Lean の対応表](records/kinetic/claims.tsv) · [点ごとの判定](examples/kinetic.py) |
| 45 | 無圧せん断流の収支から、各相の運動と領域のずれをどこまで決められるか | [英語論文](output/pdf/euler.pdf) · [編集用原稿](papers/euler.typ) · [日本語解説と検証手順](records/euler/README.md) · [Lean の対応表](records/euler/claims.tsv) |
| 46 | 固気液の51式で、同じ条件から複数の解が生じるときにも熱交換の範囲を保証できるか | [英語論文](output/pdf/exchange.pdf) · [編集用原稿](papers/exchange.typ) · [日本語解説と検証手順](records/exchange/README.md) · [Lean の対応表](records/exchange/claims.tsv) · [有理数計算例](examples/exchange.py) |
| 47 | 界面の位置がずれるとき、近くに解があることと場・加熱の誤差をどう保証するか | [英語論文](output/pdf/validation.pdf) · [編集用原稿](papers/validation.typ) · [日本語解説と検証手順](records/validation/README.md) · [Lean の対応表](records/validation/claims.tsv) |
| 48 | 同じ加熱収支を持つ二つの解を、終端のエントロピー分布で区別できるか | [英語論文](output/pdf/onset.pdf) · [編集用原稿](papers/onset.typ) · [日本語解説と検証手順](records/onset/README.md) · [Lean の対応表](records/onset/claims.tsv) · [復元計算](examples/onset.py) |
| 49 | 圧力を最も正確に推定する方法と、一つの衝撃波を選ぶ方法で誤差はどう変わるか | [英語論文](output/pdf/drive_report.pdf) · [編集用原稿](papers/drive_report.typ) · [日本語解説と検証手順](records/drive_report/README.md) · [Lean の対応表](records/drive_report/claims.tsv) · [強さと熱](examples/drive.py) · [圧力](examples/drive_window.py) |
| 50 | 数値セルが衝撃波を横切るとき、液体と固体の熱量と熱移動率を同じ物理解でどこまで再現できるか | [英語論文](output/pdf/transport_report.pdf) · [編集用原稿](papers/transport_report.typ) · [日本語解説と検証手順](records/transport_report/README.md) · [Lean の対応表](records/transport_report/claims.tsv) · [許容値の計算](examples/transport.py) |
| 51 | 温度に対する応答をリプシッツ連続な関数で近似すれば解は一つに決まるか。移動衝撃波の下でどこまで異なる熱履歴を選べるか | [英語論文](output/pdf/selection_report.pdf) · [編集用原稿](papers/selection_report.typ) · [日本語解説と検証手順](records/selection_report/README.md) · [Lean の対応表](records/selection_report/claims.tsv) |
| 52 | 一つの物理解を返すにはどれだけの誤差を許す必要があるか。終端だけを検査すると何を見落とすか | [英語論文](output/pdf/power_report.pdf) · [編集用原稿](papers/power_report.typ) · [日本語解説と検証手順](records/power_report/README.md) · [Lean の対応表](records/power_report/claims.tsv) · [終端と最大誤差の判定](examples/power.py) |
| 53 | 熱収支と場を同時にどこまで保証できるか。衝撃波の前後を最も正しく判定する波面はどこか | [英語論文](output/pdf/wave_report.pdf) · [編集用原稿](papers/wave_report.typ) · [日本語解説と検証手順](records/wave_report/README.md) · [Lean の対応表](records/wave_report/claims.tsv) · [熱収支と場の誤差計算器](examples/wave.py) |
| 54 | 波の強度と加熱8項の積分誤差を同時に保証できるか。界面位置の誤差をどう含めるか | [英語論文](output/pdf/quad_report.pdf) · [編集用原稿](papers/quad_report.typ) · [日本語解説と検証手順](records/quad_report/README.md) · [Lean の対応表](records/quad_report/claims.tsv) · [8項の積分計算器](examples/quad.py) |

## 証明を調べる

[形式化の共通ソース](proofs/formal)は、[記録](records)の単位ごとに `roots.txt` からローカル依存をたどります。第44〜54稿と各稿の独立例は `verify_example.py` で対象のファイル名を拡張子なしで指定します。Lean の環境は 4.19.0、mathlib は `c44e0c8ee63ca166450922a373c7409c5d26b00b` です。Python 3.10 以上、Git、Lean のツールチェインと Lake を使用します。

初回の依存取得にはネットワークが必要です。取得済みの同じリビジョンのプロジェクトを環境変数 `MATHLIB_PROJECT` に指定すれば、取得を省けます。

```sh
cd research
(cd proofs && lake update && lake exe cache get)
python3 verify.py pressure --list
python3 verify.py pressure
python3 verify.py ledger --keep
python3 -B verify_example.py kinetic
python3 -B verify_example.py euler
python3 -B verify_example.py exchange
python3 -B verify_example.py validation
python3 -B verify_example.py onset
python3 -B verify_example.py drive_report
python3 -B verify_example.py transport_report
python3 -B verify_example.py selection_report
python3 -B verify_example.py power_report
python3 -B verify_example.py wave_report
python3 -B verify_example.py quad_report
python3 -B verify_example.py free_result
python3 -B verify_example.py heat_order
python3 -B verify_example.py validation_limits
python3 -B check_records.py
python3 examples/check_ledger.py build/ledger-cases
```

`--keep` は再検査済みのコンパイル結果を数値例用に保持します。`check_records.py` は保存した証明ファイルの指紋と定理名を照合します。`python3 verify.py all` で `proofs/formal` 内の全形式化をまとめて再検査します。各回の詳細なログは `build/` 内の新しいディレクトリに保存されます。`--list` は検査対象とソース指紋の確認用です。`--record` はカーネル再検査との一致を確認した後に検査結果の要約を保存します。既存の検査記録と照合する際は、対象ファイルと監査プログラムから再計算した指紋を確認してください。

既定の検査はローカルのコンパイル結果を用いず、`--trust=0 -DwarningAsError=true` で作り直します。定理の依存公理には `propext`、`Classical.choice`、`Quot.sound` だけを認めます。明示的に命名した定理・補題の数と、コンパイラが生成したものを含むカーネル内の定理数は異なります。実行専用の宣言は再検査の対象外です。定理の省略、再検査と監査の件数不一致、ローカルで追加した公理があれば検査は失敗します。

検査済みの依存ファイルを使う場合は任意で `--reuse` を加えます。自分の環境で `--keep` を付けて正常終了した記録から、ソースとコンパイル結果の指紋が確認できるものだけを使います。全定理の公理検査と全モジュールのカーネル再検査は毎回行います。`audit.txt` 末尾に再利用数と検査プログラムの指紋を併記します。第三者から取得したビルドディレクトリでこのオプションを使わず、初回は通常の検査を実行してください。

### 全体を照合する

[全体の監査記録](records/all/audit.txt)では、`proofs/formal` の全 4,039 モジュールについて定理の依存公理を調べ、全件をカーネルで再検査しました。既存の 4,010 モジュールは指紋の一致した検査済みのコンパイル結果を利用し、追加した 29 モジュールは新たにビルドしました。ソースで命名した定理・補題は 24,129 件、コンパイラ生成分を含めたカーネルの検査対象は 42,749 件です。複数のモジュールで生成された同じ定理は、型と証明項などの一致を確かめ、重複する 307 件を除いています。

第25〜43稿で追加した 2,079 モジュールの命名済み定理・補題 12,870 件は、各稿の `claims.tsv` からたどれます。[第24稿の8項の個別証明](records/coupled/README.md#機械検査と研究上の位置付け)や[第42稿の追加の解族と測定例](records/general/README.md#形式証明の再実行)、[第43稿の格子・運動と生成証明](records/evolve/README.md#形式証明の再実行)、[第44稿の新規99件](records/kinetic/README.md#検証手順と限界)、[第45稿の新規106件](records/euler/README.md#検証手順と限界)、[第46稿の新規114件](records/exchange/README.md#検証手順と限界)、[第47稿の新規254件](records/validation/README.md#検証手順と限界)、[第48稿の新規529件](records/onset/README.md#検証手順と限界)、[第49稿の新規340件](records/drive_report/README.md#検証手順と限界)、[第50稿の新規865件](records/transport_report/README.md#検証手順と限界)、[第51稿の新規412件](records/selection_report/README.md#検証手順と限界)、[第52稿の新規541件](records/power_report/README.md#検証手順と限界)、[第53稿の新規481件](records/wave_report/README.md#検証手順と限界)、[第54稿の新規755件](records/quad_report/README.md#検証手順と限界)は別集計です。各稿でファイルを共有するため、全体の件数は論文別の定理数の単純な合計とは異なります。

`check_records.py` は論文別の監査記録 47 組がカバーするファイルの和集合と全ソースが一致することを確認し、全体の指紋、明示した定理名の数、依存公理、監査とカーネルの件数を照合します。ファイルの照合だけでは証明を再実行しません。

```sh
cd research
python3 -B check_records.py
python3 -B -W error -m unittest test_records test_general_records test_continuum_records test_free_records examples.test_evolve examples.test_kinetic examples.test_exchange examples.test_onset examples.test_drive examples.test_drive_window examples.test_transport examples.test_power examples.test_wave examples.test_quad
python3 -B verify.py all --keep
python3 -B verify.py all --reuse
```

最初の全体検査はローカルモジュールを作り直します。次の検査は検証済みのコンパイル結果を利用し、全件をもう一度カーネルで調べます。全体検査では、定理名をまとめて扱うワーカースレッドに `-s65536` を指定します。カーネルの再検査はメインスレッドで動くため、スタックの上限が 48 MiB より低ければ、検査用の子プロセス内だけで OS のハードリミットの範囲内で 48 MiB まで引き上げます。衝撃波の [別の検査](../kasumi-cae/docs/shock.md) はここでの集計に含みません。

## 原稿を組み直す

```sh
cd research
uv run --no-project --with typst==0.15.2 python typeset.py
```

出力は `output/pdf/` です。第1〜24稿には図のある日本語案内と共通の配色を使う [専用の組版](papers/_guide_style.typ) を、第25稿以降には [報告用の組版](papers/style.typ) を使います。引数で `pressure` のように原稿の名前を指定できます。版面・数式・グラフはテキスト原稿に含めており、コンパイラの内蔵フォントだけを使います。原稿、図、実行時間、入力の解釈や先行研究の判断まで Lean の証明が検証するわけではありません。

### 日本語の案内ページを作り直す

```sh
cd research
uv run --no-project --python 3.12 --with pymupdf==2.3 --with markdown-it-py==4.4.0 \
  --with latex2mathml==3.81.1 --with budoux==0.11.0 python guide/build.py
```

[guide/papers.toml](guide/papers.toml) で対象の24論文と3件の補足資料、論文の要点を指定します。図は `output/pdf/` の PDF、くわしい解説は指定した資料の `records/*/README.md` から取ります。どれかを直したら作り直してください。末尾に `--check` を付けると、書き込まずに、`output/guide/` が最新かどうかだけを調べます。読めない数式や切れたリンクがあると、エラーで止まります。
