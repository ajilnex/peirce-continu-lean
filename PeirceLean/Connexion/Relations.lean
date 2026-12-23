import Mathlib

/-!
  Peut-on définir un continu par une relation entre deux points ? Enquête E010.
-/

namespace Relations

/-- Première règle de Peirce (RLT 248-249) : « if A is r to B and B is r to C then in every
case C is r to A ». Avec quatre individus, dont deux quelconques sont toujours reliés dans un
sens et un seul, elle est impossible. -/
theorem premiere_regle_impossible {X : Type*} (r : X → X → Prop)
    (total : ∀ a b, a ≠ b → r a b ∨ r b a) (asym : ∀ a b, r a b → ¬ r b a)
    (regle : ∀ a b c, r a b → r b c → r c a) {a b c d : X} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have lem : ∀ x y z, r x y → z ≠ x → z ≠ y → r y z ∧ r z x := by
    intro x y z hxy hzx hzy
    have h1 : r y z := by
      rcases total y z (Ne.symm hzy) with h | h
      · exact h
      · exfalso
        rcases total z x hzx with h' | h'
        · exact asym _ _ h (regle _ _ _ h' hxy)
        · exact asym _ _ hxy (regle _ _ _ h' h)
    exact ⟨h1, regle _ _ _ hxy h1⟩
  have core : ∀ x y z w, r x y → z ≠ x → z ≠ y → w ≠ x → w ≠ y → w ≠ z → False := by
    intro x y z w hxy hzx hzy hwx hwy hwz
    have h1 := lem x y z hxy hzx hzy
    have h2 := lem x y w hxy hwx hwy
    have h3 := lem y z w h1.1 hwy hwz
    exact asym _ _ h2.1 h3.2
  rcases total a b hab with h | h
  · exact core a b c d h (Ne.symm hac) (Ne.symm hbc) (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd)
  · exact core b a c d h (Ne.symm hbc) (Ne.symm hac) (Ne.symm hbd) (Ne.symm had) (Ne.symm hcd)

/-- Avec trois individus, la règle est possible : c'est l'ordre circulaire. -/
theorem premiere_regle_possible_a_trois :
    ∃ r : Fin 3 → Fin 3 → Prop, (∀ a b, a ≠ b → r a b ∨ r b a) ∧ (∀ a b, r a b → ¬ r b a) ∧
      ∀ a b c, r a b → r b c → r c a := by
  refine ⟨fun a b => b = a + 1, ?_, ?_, ?_⟩ <;> decide

/-- Seconde règle (RLT 250) : l'ordre linéaire. Si aucun individu possible ne manque, pas même
aux bouts, deux individus font exception, et aucune transformation qui respecte la relation ne
les confond avec d'autres. « The generality of the case is destroyed by those two points of
discontinuity, — the extremities. » -/
theorem extremites_fixes {X : Type*} [CompleteLinearOrder X] (φ : X ≃o X) :
    φ ⊥ = ⊥ ∧ φ ⊤ = ⊤ := ⟨φ.map_bot, φ.map_top⟩

/-- Un ordre linéaire complet qui a au moins deux individus n'est donc jamais homogène. -/
theorem relation_dyadique_non_homogene {X : Type*} [CompleteLinearOrder X] [Nontrivial X] :
    ∃ x y : X, ∀ φ : X ≃o X, φ x ≠ y := by
  refine ⟨⊥, ⊤, fun φ => ?_⟩
  rw [φ.map_bot]
  exact bot_ne_top

/-- L'ordre circulaire ne change pas quand le cercle tourne. -/
theorem btw_tourner (a b c s : AddCircle (1 : ℝ)) :
    Btw.btw (a + s) (b + s) (c + s) ↔ Btw.btw a b c := by
  induction a using QuotientAddGroup.induction_on with | _ a => ?_
  induction b using QuotientAddGroup.induction_on with | _ b => ?_
  induction c using QuotientAddGroup.induction_on with | _ c => ?_
  induction s using QuotientAddGroup.induction_on with | _ s => ?_
  rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
    QuotientAddGroup.btw_coe_iff', QuotientAddGroup.btw_coe_iff', add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub]

/-- Relation triadique : « A is r to B for C », en partant de A dans un sens donné on atteint
B avant C. Sur le cercle, tous les points se valent : une transformation qui respecte la
relation envoie n'importe quel point sur n'importe quel autre. -/
theorem relation_triadique_homogene (x y : AddCircle (1 : ℝ)) :
    ∃ φ : AddCircle (1 : ℝ) ≃ AddCircle (1 : ℝ), φ x = y ∧
      ∀ a b c, Btw.btw (φ a) (φ b) (φ c) ↔ Btw.btw a b c := by
  refine ⟨Equiv.addRight (y - x), ?_, fun a b c => ?_⟩
  · show x + (y - x) = y
    abel
  · exact btw_tourner a b c (y - x)

end Relations
