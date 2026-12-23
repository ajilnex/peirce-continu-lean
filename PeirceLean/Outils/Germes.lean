import Mathlib

/-!
  Des degrés de vérité pris à la limite d'une collection d'étages.

  Un germe est une fonction définie sur les étages, deux fonctions comptant pour la même si
  elles coïncident sur « presque tous » les étages, au sens d'un filtre l.
-/

open Filter

/-- Si les degrés de vérité de chaque étage forment une algèbre de Heyting, ceux de la limite
en forment une aussi. -/
noncomputable instance heytingGermes {I : Type*} (l : Filter I) {H : Type*} [HeytingAlgebra H] :
    HeytingAlgebra (Germ l H) where
  __ := (inferInstance : Lattice (Germ l H))
  __ := (inferInstance : BoundedOrder (Germ l H))
  himp := Germ.map₂ (· ⇨ ·)
  le_himp_iff a b c := by
    refine Germ.inductionOn₃ a b c fun f g h => ?_
    show (∀ᶠ k in l, f k ≤ g k ⇨ h k) ↔ ∀ᶠ k in l, f k ⊓ g k ≤ h k
    exact eventually_congr (Eventually.of_forall fun k => le_himp_iff)
  compl := Germ.map (·ᶜ)
  himp_bot a := by
    refine Germ.inductionOn a fun f => ?_
    show (Germ.ofFun (fun k => f k ⇨ ⊥) : Germ l H) = Germ.ofFun fun k => (f k)ᶜ
    exact Germ.coe_eq.mpr (Eventually.of_forall fun k => himp_bot (f k))

/-- Un degré est le vrai à la limite s'il est le vrai à presque tous les étages. -/
theorem germe_vrai {I : Type*} (l : Filter I) {H : Type*} [HeytingAlgebra H] (f : I → H) :
    (Germ.ofFun f : Germ l H) = ⊤ ↔ ∀ᶠ i in l, f i = ⊤ := by
  constructor
  · intro h
    have h' : (Germ.ofFun f : Germ l H) = Germ.ofFun fun _ => ⊤ := h
    exact Germ.coe_eq.mp h'
  · intro h
    show (Germ.ofFun f : Germ l H) = Germ.ofFun fun _ => ⊤
    exact Germ.coe_eq.mpr h

/-- Et le faux s'il est le faux à presque tous les étages. -/
theorem germe_faux {I : Type*} (l : Filter I) {H : Type*} [HeytingAlgebra H] (f : I → H) :
    (Germ.ofFun f : Germ l H) = ⊥ ↔ ∀ᶠ i in l, f i = ⊥ := by
  constructor
  · intro h
    have h' : (Germ.ofFun f : Germ l H) = Germ.ofFun fun _ => ⊥ := h
    exact Germ.coe_eq.mp h'
  · intro h
    show (Germ.ofFun f : Germ l H) = Germ.ofFun fun _ => ⊥
    exact Germ.coe_eq.mpr h
