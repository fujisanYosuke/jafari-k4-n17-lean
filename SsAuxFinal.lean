import SsAuxMain
import SsAux19

/-!
# 主予想の Lean 文面 `Jafari.Conjecture` を仮定なしで得る

支持 20 点以上は `SsAux.largeSupportBound`, 支持 19 点は `SsAux.minimumSupportBound` を使う.
Chen の証明には依存しない. 結合は既存の `Jafari.conjecture_of_support_bounds` による.
-/
namespace SsAux
open Finset

/-- 主予想の Lean 文面（`3061 ≤ N ≤ 3876`, 仮定なし）. -/
theorem conjecture : Jafari.Conjecture :=
  Jafari.conjecture_of_support_bounds minimumSupportBound largeSupportBound

/-- 参考: `predicted` 以外の定義を展開した文面. -/
theorem conjecture_explicit (α : Type) [DecidableEq α] (F : Finset (Finset α)) (N : ℕ)
    (hlo : 3061 ≤ N) (hhi : N ≤ 3876) (hF : ∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F)
    (hN : (F.filter (fun S => S.card = 4)).card = N) :
    Jafari.predicted N ≤ (F.filter (fun S => 17 ≤ S.card)).card :=
  conjecture α F N hlo hhi hF hN

#print axioms conjecture
#print axioms conjecture_explicit

end SsAux
