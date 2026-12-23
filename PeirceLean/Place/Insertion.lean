import PeirceLean.Outils.Rang

/-!
  De la place entre les points marqués. Enquête E011.
-/

namespace Place

/-- Une ligne L laisse de la place entre deux groupes de points marqués, si nombreux
soient-ils, dès que le premier groupe est tout entier avant le second. Les groupes sont
indexés par des types de l'univers des ensembles ; L vit dans l'univers supérieur. -/
def PlaceEntre (L : Type 1) [LinearOrder L] : Prop :=
  ∀ (ι κ : Type) (a : ι → L) (b : κ → L), (∀ i j, a i < b j) →
    ∃ x, (∀ i, a i < x) ∧ (∀ j, x < b j)

/-- La même place, dite pour des parties de la ligne au lieu de familles. -/
theorem PlaceEntre.petits {L : Type 1} [LinearOrder L] (hL : PlaceEntre L) (A B : Set L)
    [Small.{0} A] [Small.{0} B] (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ x, (∀ a ∈ A, a < x) ∧ (∀ b ∈ B, x < b) := by
  obtain ⟨x, h1, h2⟩ := hL (Shrink.{0} A) (Shrink.{0} B)
    (fun i => ((equivShrink A).symm i).1) (fun j => ((equivShrink B).symm j).1)
    (fun i j => h _ ((equivShrink A).symm i).2 _ ((equivShrink B).symm j).2)
  refine ⟨x, fun a ha => ?_, fun b hb => ?_⟩
  · simpa using h1 (equivShrink A ⟨a, ha⟩)
  · simpa using h2 (equivShrink B ⟨b, hb⟩)

/-- S'il y a toujours de la place, les points de la ligne ne forment pas un ensemble. -/
theorem place_donc_supermultitude (L : Type 1) [LinearOrder L] (hL : PlaceEntre L) :
    ¬ Small.{0} L := by
  intro hs
  obtain ⟨x, hx, -⟩ := hL (Shrink.{0} L) Empty (equivShrink L).symm (fun j => j.elim)
    (fun _ j => j.elim)
  have h := hx (equivShrink L x)
  rw [Equiv.symm_apply_apply] at h
  exact lt_irrefl _ h

/-- S'il y a toujours de la place, on peut marquer entre deux groupes de points autant de
points qu'on veut, dans l'ordre linéaire qu'on veut. -/
theorem place_pour_toute_multitude {L : Type 1} [LinearOrder L] (hL : PlaceEntre L)
    (P : Type) [LinearOrder P] {ι κ : Type} (a : ι → L) (b : κ → L)
    (hab : ∀ i j, a i < b j) :
    ∃ f : P → L, (∀ p q, p < q → f p < f q) ∧ (∀ i p, a i < f p) ∧ (∀ p j, f p < b j) := by
  classical
  obtain ⟨x0, -, -⟩ := hL ι κ a b hab
  obtain ⟨rang, -, hinj, -⟩ := existe_rang P
  let r : P → P → Prop := fun p q => rang p < rang q
  have wf : WellFounded r := InvImage.wf rang wellFounded_lt
  let Bon : ∀ p, (∀ q, r q p → L) → L → Prop := fun p g x =>
    (∀ i, a i < x) ∧ (∀ j, x < b j) ∧
    (∀ q (h : r q p), q < p → g q h < x) ∧ (∀ q (h : r q p), p < q → x < g q h)
  let F : ∀ p, (∀ q, r q p → L) → L := fun p g =>
    if h : ∃ x, Bon p g x then Classical.choose h else x0
  let f : P → L := wf.fix F
  have hf : ∀ p, f p = F p (fun q _ => f q) := fun p => wf.fix_eq F p
  have key : ∀ p, Bon p (fun q _ => f q) (f p) := by
    intro p
    induction p using wf.induction with
    | _ p ih =>
      have hex : ∃ x, Bon p (fun q _ => f q) x := by
        obtain ⟨x, hx1, hx2⟩ := hL (ι ⊕ {q : P // r q p ∧ q < p}) (κ ⊕ {q : P // r q p ∧ p < q})
          (Sum.elim a (fun q => f q.1)) (Sum.elim b (fun q => f q.1)) (by
            rintro (i | ⟨q, hq, hqp⟩) (j | ⟨q', hq', hqp'⟩)
            · exact hab i j
            · exact (ih q' hq').1 i
            · exact (ih q hq).2.1 j
            · show f q < f q'
              have hlt : q < q' := hqp.trans hqp'
              rcases lt_trichotomy (rang q) (rang q') with h | h | h
              · exact (ih q' hq').2.2.1 q h hlt
              · exact absurd (hinj h) (ne_of_lt hlt)
              · exact (ih q hq).2.2.2 q' h hlt)
        exact ⟨x, fun i => hx1 (Sum.inl i), fun j => hx2 (Sum.inl j),
          fun q hq hqp => hx1 (Sum.inr ⟨q, hq, hqp⟩),
          fun q hq hqp => hx2 (Sum.inr ⟨q, hq, hqp⟩)⟩
      have hval : f p = Classical.choose hex := by
        rw [hf p]
        exact dite_eq_left hex
      rw [hval]
      exact Classical.choose_spec hex
  refine ⟨f, ?_, fun i p => (key p).1 i, fun p j => (key p).2.1 j⟩
  intro p q hpq
  rcases lt_trichotomy (rang p) (rang q) with h | h | h
  · exact (key q).2.2.1 p h hpq
  · exact absurd (hinj h) (ne_of_lt hpq)
  · exact (key p).2.2.2 q h hpq

end Place
