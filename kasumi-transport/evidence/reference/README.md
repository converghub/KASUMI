# 静水頭を分離した試験の記録

同梱ファイル `sha256.txt` にある13ファイルの版を使用した。後続版からはリポジトリ直下で `git log --diff-filter=A --format=%H -- kasumi-transport/evidence/reference/sha256.txt` でコミットを特定できる。追試の際はこの版を別の作業ディレクトリで展開し、`kasumi-transport` から `shasum -a256 -c evidence/reference/sha256.txt` と `make` を実行する。

物体数の試験は `trial4` で終了。409万6000個、12秒相当、気液の体積率に対する固体の排除なし。`round_bound_J` は整数化した交換力積から速度を書き戻す前の予測で、格納済みの散逸の保証ではない。`rejected` はこの予測値のしきい値による棄却数で、整数化するとゼロになる微小な力積を含まない。

| 条件 | 初回の面速度差 L2 ノルム (m/s) | 初回の補正前後比 |
|---|---:|---:|
| 512×128×512、初期圧力ゼロ、4回 | 4.58242 | 0.21542 |
| 層ごとの基準静水圧を分離、4回 | 0.0522667 | 0.0113423 |
| 同上、初回12回 | 0.000474982 | 0.000103075 |

分離により暫定速度が変わるので比の分母は異なる。層状の別配置では、4回や12回で逆に発散が増幅する例がある。この版は圧力反復の未収束を強制停止せず、第17稿と同様に微小な追加時間刻みの可能性を残している。大規模試験での有無は記録から判定できない。計算負荷の記録として扱い、実務での設計値に使わない。

`trial4` 以外は `MTL_DEBUG_LAYER=1`、`--every 10 --steps 2` に続けて下記の追加指定を与えた。重複した場合は最後の値が有効。

```text
flat --flat --sub 6 --steps 24
flatOff --unbalanced --flat --sub 6 --steps 24
cold --n 512 --empty --unbalanced --start-cycles 4
diff --n 512 --empty --start-cycles 4
warm --n 512 --empty
warm16 --n 512 --empty --start-cycles 16
cold384 --n 384 --empty --unbalanced --start-cycles 4
warm384 --n 384 --empty
guard --n 96 --grid 80 10 80 --sub 6 --beta .62 --steps 128
drop --n 96 --grid 80 10 80 --sub 6 --beta .62 --steps 128 --unguarded
trial4 --n 512 --grid 320 40 320 --a .026875 --c .0225 --bin .055 --sub 6 --beta .62 --steps 4000 --every 25 --limit .88
```

`gpu_ms` は記録時点の区間、`.log` の中央値と95パーセンタイルは11区間目以降（10区間以下なら最終値のみ）。`tank buffers` には物体接触クラス内のバッファが入らない。実測した `.csv` には全場の詳細、全副刻みの前後値や、浮動小数点の各演算結果までは含まれない。
