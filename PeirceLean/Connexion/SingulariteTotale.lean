import Mathlib

/-!
  La singularité totale d'une ligne (CP 4.223, 1897). Enquête E010.

  Peirce compte, en chaque point singulier, de combien le nombre de façons de le quitter excède
  deux, puis prend la moitié de la somme. Il affirme deux choses : ce nombre est l'opposé du
  nombre de Listing (points moins arcs), et « No line can have a fractional total singularity ».

  Ici, une ligne est donnée par ses points marqués et par ses arcs. Chaque arc a deux bouts,
  posés sur des points marqués, qui peuvent être le même.
-/

namespace SingulariteTotale

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]

/-- Le nombre de façons de quitter le point s : une par bout d'arc posé en s. -/
def facons (bouts : T → S × S) (s : S) : ℤ :=
  ∑ t, ((if (bouts t).1 = s then 1 else 0) + (if (bouts t).2 = s then 1 else 0))

/-- La somme des excès sur deux vaut deux fois (arcs moins points). -/
theorem somme_des_exces (bouts : T → S × S) :
    ∑ s, (facons bouts s - 2) = 2 * ((Fintype.card T : ℤ) - Fintype.card S) := by
  have h1 : ∀ t, ∑ s, ((if (bouts t).1 = s then (1 : ℤ) else 0) +
      (if (bouts t).2 = s then 1 else 0)) = 2 := by
    intro t
    rw [Finset.sum_add_distrib]
    simp
  have h2 : ∑ s, facons bouts s = ∑ _t : T, (2 : ℤ) := by
    unfold facons
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => h1 t
  rw [Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- « No line can have a fractional total singularity » : la somme des excès est paire. -/
theorem jamais_fractionnaire (bouts : T → S × S) :
    ∃ n : ℤ, ∑ s, (facons bouts s - 2) = 2 * n :=
  ⟨_, somme_des_exces bouts⟩

end SingulariteTotale
