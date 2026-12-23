import Mathlib

/-!
  Outils communs : numéroter une collection par des ordinaux.
  Ce sont des formes du théorème du bon ordre (Zermelo 1904) ; elles utilisent l'axiome du
  choix.
-/

/-- Une numérotation injective d'un type quelconque par des ordinaux bornés. -/
theorem existe_rang (P : Type) :
    ∃ (rang : P → Ordinal.{0}) (κ : Ordinal.{0}),
      Function.Injective rang ∧ ∀ p, rang p < κ :=
  ⟨fun p => Ordinal.typein (WellOrderingRel : P → P → Prop) p,
    Ordinal.type (WellOrderingRel : P → P → Prop),
    Ordinal.typein_injective _, fun p => Ordinal.typein_lt_type _ p⟩

theorem ordinaux_infinis : Cardinal.aleph0 ≤ Cardinal.mk Ordinal.{0} := by
  rw [Cardinal.aleph0_le_mk_iff]
  exact Infinite.of_injective (fun n : ℕ => (n : Ordinal.{0})) Nat.cast_injective

/-- Une collection répartie en étages, indexés par les ordinaux, dont chacun est un ensemble,
n'a pas plus d'individus qu'il n'y a d'ordinaux. -/
theorem existe_rang_etages {X : Type 1} (r : X → Ordinal.{0})
    (h : ∀ α, Small.{0} {x | r x = α}) : Nonempty (X ↪ Ordinal.{0}) := by
  classical
  have hR : ∀ α : Ordinal.{0}, ∃ R : X → Ordinal.{0},
      ∀ x y, r x = α → r y = α → R x = R y → x = y := by
    intro α
    haveI := h α
    obtain ⟨rang, -, hinj, -⟩ := existe_rang (Shrink.{0} {x | r x = α})
    refine ⟨fun x => if hx : r x = α then rang (equivShrink {x | r x = α} ⟨x, hx⟩) else 0, ?_⟩
    intro x y hx hy hxy
    dsimp only at hxy
    rw [dite_eq_left hx, dite_eq_left hy] at hxy
    exact congrArg Subtype.val ((equivShrink _).injective (hinj hxy))
  choose R hR using hR
  have hcard : Cardinal.mk (Ordinal.{0} × Ordinal.{0}) = Cardinal.mk Ordinal.{0} := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_eq_self ordinaux_infinis
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  refine ⟨⟨fun x => e (r x, R (r x) x), fun x y hxy => ?_⟩⟩
  have h1 : (r x, R (r x) x) = (r y, R (r y) y) := e.injective hxy
  have h2 : r x = r y := congrArg Prod.fst h1
  have h3 : R (r x) x = R (r y) y := congrArg Prod.snd h1
  rw [← h2] at h3
  exact hR (r x) x y rfl h2.symm h3
