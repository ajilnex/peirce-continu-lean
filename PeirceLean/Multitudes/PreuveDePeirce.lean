import Mathlib

/-!
  La preuve de Peirce que toute collection est plus petite qu'une autre, et l'endroit où son
  argument sur la réunion de toutes les multitudes se trompe. Enquête E013.
-/

open Cardinal

namespace PreuveDePeirce

/-- La preuve de Peirce (NEM 3:468-469). Soit σ « such a relation as no two d′s bear to the
same d », c'est-à-dire que deux sous-collections différentes ne sont jamais σ du même
individu. Alors une sous-collection n'est σ d'aucun individu : celle que Peirce appelle
« alpha d″ », formée des individus d tels qu'aucune sous-collection contenant d ne soit σ
de d. -/
theorem collection_depassee {D : Type*} (σ : Set D → D → Prop)
    (hσ : ∀ S T d, σ S d → σ T d → S = T) : ∃ S, ∀ d, ¬ σ S d := by
  let alpha : Set D := {d | ¬ ∃ S, σ S d ∧ d ∈ S}
  refine ⟨alpha, fun d hd => ?_⟩
  have h1 : d ∉ alpha := by
    intro h
    have h' : ¬ ∃ S, σ S d ∧ d ∈ S := h
    exact h' ⟨alpha, hd, h⟩
  have h2 : d ∈ alpha := by
    show ¬ ∃ S, σ S d ∧ d ∈ S
    rintro ⟨S, hS, hdS⟩
    rw [hσ S alpha d hS hd] at hdS
    exact h1 hdS
  exact h1 h2

/-- La multitude de la réunion de toutes les multitudes de l'échelle de Peirce. -/
noncomputable def toutes : Cardinal.{0} := ⨆ n : ℕ, Cardinal.beth.{0} n

theorem echelle_bornee : BddAbove (Set.range fun n : ℕ => Cardinal.beth.{0} n) :=
  Cardinal.bddAbove_of_small

/-- Une opération de plus sur chaque barreau ne change rien à la réunion : c'est vrai, comme
le dit Peirce (NEM 3:86). -/
theorem operation_de_plus_sur_chaque_barreau :
    (⨆ n : ℕ, (2 : Cardinal.{0}) ^ Cardinal.beth.{0} n) = toutes := by
  have h : ∀ n : ℕ, (2 : Cardinal.{0}) ^ Cardinal.beth.{0} n = Cardinal.beth.{0} ((n + 1 : ℕ)) := by
    intro n
    rw [Nat.cast_add, Nat.cast_one, Cardinal.beth_add_one]
  have hb : BddAbove (Set.range fun n : ℕ => (2 : Cardinal.{0}) ^ Cardinal.beth.{0} n) :=
    Cardinal.bddAbove_of_small
  apply le_antisymm
  · refine ciSup_le' fun n => ?_
    rw [h n]
    exact le_ciSup echelle_bornee (n + 1)
  · refine ciSup_le' fun n => ?_
    exact (Cardinal.cantor _).le.trans (le_ciSup hb n)

/-- Mais une opération de plus sur la réunion elle-même la dépasse toujours. Peirce passe de
l'un à l'autre : il compte les opérations sans tenir compte de leur ordre. -/
theorem operation_de_plus_sur_la_reunion : toutes < 2 ^ toutes := Cardinal.cantor _

end PreuveDePeirce
