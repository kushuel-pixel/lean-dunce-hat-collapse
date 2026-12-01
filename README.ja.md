# ダンス帽 × 閉区間：131手の崩壊から連続収縮まで

既知の例を再現し、自分の例に検証部品を転用するための小さなLeanプロジェクトです。17枚の三角形で与えられるダンス帽と閉区間の直積を、51個の四面体に分けます。263個の非空な面を131手で頂点12へ崩壊できることを確認し、各手の変形をつないで、実際の直積の連続収縮まで証明します。終点は変形中ずっと固定されます。

- **まず読む**：[DunceProductContraction.lean](DunceProductContraction.lean) の `product_contracts_to_vertex12`
- **再現する**：リポジトリのルートで `lake exe cache get` → `lake build` → `lake env lean DunceHatCollapse.lean`
- **部品を使う**：[TrianglePrismReuse.lean](TrianglePrismReuse.lean) が最小の応用例です。別に探索した15手を、同じ崩壊列の検査と連続変形の補題で確認しています。

一般のZeeman予想の解決ではありません。直積との同一視の区分線形性は確認していますが、収縮そのものの区分線形性までは主張しません。出典は[英語README](README.md#references)にあります。

## 関連するLean形式化

[Tau Cetiのダンス帽の形式化](https://github.com/TauCetiProject/TauCeti/blob/f6a70c1b68fb4b512b07b51ae3725c4785d8a768/TauCeti/AlgebraicTopology/SimplicialComplex/DunceHat.lean) でも、階段状の柱体を崩壊させる131手をLeanで検証しています。こちらは、頂点リストで手順を追い、崩壊列を連続変形につなぎ、小さな三角柱に検証部品を使い回せる独立した実例です。

このリポジトリのオリジナル部分は [Apache License 2.0](LICENSE) です。依存ライブラリにはそれぞれのライセンスが適用されます。
