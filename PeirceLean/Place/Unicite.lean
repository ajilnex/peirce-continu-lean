import PeirceLean.Place.Ligne
import PeirceLean.Place.Hachoir

/-!
  La place suffit : unicité, homogénéité et réflexivité de la ligne. Enquête E011.
-/

namespace Place

section Prolongement

variable {L M : Type 1} [LinearOrder L] [LinearOrder M]

/-- Deux couples de points sont rangés de la même manière sur L et sur M. -/
def Compatible (c d : L × M) : Prop := (c.1 < d.1 ↔ c.2 < d.2) ∧ (d.1 < c.1 ↔ d.2 < c.2)

theorem compatible_symm {c d : L × M} (h : Compatible c d) :
    Compatible d c := ⟨h.2, h.1⟩

theorem compatible_refl (c : L × M) : Compatible c c :=
  ⟨⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩,
    ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩⟩

theorem compatible_eq {c d : L × M} (h : Compatible c d) (h1 : c.1 = d.1) : c.2 = d.2 := by
  rcases lt_trichotomy c.2 d.2 with h2 | h2 | h2
  · exact absurd (h.1.mpr h2) (by rw [h1]; exact lt_irrefl _)
  · exact h2
  · exact absurd (h.2.mpr h2) (by rw [h1]; exact lt_irrefl _)

/-- Si M a toujours de la place, on peut toujours placer sur M un point de plus de L. -/
theorem placer (hM : PlaceEntre M) (S : Set (L × M)) [Small.{0} S]
    (hS : ∀ c ∈ S, ∀ d ∈ S, Compatible c d) (x : L) : ∃ y, ∀ c ∈ S, Compatible c (x, y) := by
  by_cases h : ∃ c ∈ S, c.1 = x
  · obtain ⟨c, hc, rfl⟩ := h
    exact ⟨c.2, fun d hd => hS d hd c hc⟩
  · push Not at h
    have s1 : {c : L × M | c ∈ S ∧ c.1 < x} ⊆ S := by
      rintro c ⟨hc, -⟩
      exact hc
    have s2 : {c : L × M | c ∈ S ∧ x < c.1} ⊆ S := by
      rintro c ⟨hc, -⟩
      exact hc
    have : Small.{0} {c : L × M | c ∈ S ∧ c.1 < x} := small_subset s1
    have : Small.{0} {c : L × M | c ∈ S ∧ x < c.1} := small_subset s2
    obtain ⟨y, h1, h2⟩ := hM.petits (Prod.snd '' {c | c ∈ S ∧ c.1 < x})
      (Prod.snd '' {c | c ∈ S ∧ x < c.1}) (by
        rintro _ ⟨c, ⟨hc, hcx⟩, rfl⟩ _ ⟨d, ⟨hd, hdx⟩, rfl⟩
        exact (hS c hc d hd).1.mp (lt_trans hcx hdx))
    refine ⟨y, fun c hc => ?_⟩
    rcases lt_or_gt_of_ne (h c hc) with h' | h'
    · have h3 : c.2 < y := h1 _ ⟨c, ⟨hc, h'⟩, rfl⟩
      exact ⟨⟨fun _ => h3, fun _ => h'⟩,
        ⟨fun h4 => absurd h4 (not_lt.mpr h'.le), fun h4 => absurd h4 (not_lt.mpr h3.le)⟩⟩
    · have h3 : y < c.2 := h2 _ ⟨c, ⟨hc, h'⟩, rfl⟩
      exact ⟨⟨fun h4 => absurd h4 (not_lt.mpr (le_of_lt h')),
          fun h4 => absurd h4 (not_lt.mpr h3.le)⟩, ⟨fun _ => h3, fun _ => h'⟩⟩

theorem placer' (hL : PlaceEntre L) (S : Set (L × M)) [Small.{0} S]
    (hS : ∀ c ∈ S, ∀ d ∈ S, Compatible c d) (y : M) : ∃ x, ∀ c ∈ S, Compatible c (x, y) := by
  obtain ⟨x, hx⟩ := placer (L := M) (M := L) hL (Prod.swap '' S) (by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
    exact ⟨(hS c hc d hd).1.symm, (hS c hc d hd).2.symm⟩) y
  exact ⟨x, fun c hc => ⟨(hx _ ⟨c, hc, rfl⟩).1.symm, (hx _ ⟨c, hc, rfl⟩).2.symm⟩⟩

/-- Deux lignes qui n'ont pas plus de points qu'il n'y a d'ordinaux peuvent être parcourues
ensemble, point après point. -/
theorem parcourir_deux (pL : Nonempty (L ↪ Ordinal.{0})) (pM : Nonempty (M ↪ Ordinal.{0})) :
    Nonempty (L ⊕ M ↪ Ordinal.{0}) := by
  obtain ⟨f⟩ := pL
  obtain ⟨g⟩ := pM
  have hcard : Cardinal.mk (Ordinal.{0} ⊕ Ordinal.{0}) = Cardinal.mk Ordinal.{0} := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_eq_self ordinaux_infinis
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  exact ⟨(f.sumMap g).trans e.toEmbedding⟩

/-- Prolongement (Hausdorff). Si deux lignes ont toujours de la place, toute correspondance
entre des points marqués qui respecte leur ordre se prolonge en une correspondance entre les
deux lignes entières. -/
theorem prolongement (hL : PlaceEntre L) (hM : PlaceEntre M)
    (pL : Nonempty (L ↪ Ordinal.{0})) (pM : Nonempty (M ↪ Ordinal.{0}))
    {ι : Type} (u : ι → L) (v : ι → M) (huv : ∀ i j, u i < u j ↔ v i < v j) :
    ∃ φ : L ≃o M, ∀ i, φ (u i) = v i := by
  classical
  obtain ⟨j⟩ := parcourir_deux pL pM
  have wf : WellFounded (fun p q : L ⊕ M => j p < j q) := InvImage.wf j wellFounded_lt
  obtain ⟨x0, -, -⟩ := hL Empty Empty (fun i => i.elim) (fun i => i.elim) (fun i _ => i.elim)
  obtain ⟨y0, -, -⟩ := hM Empty Empty (fun i => i.elim) (fun i => i.elim) (fun i _ => i.elim)
  let Bon : L ⊕ M → L × M → Prop := fun p c =>
    (∀ x, p = Sum.inl x → c.1 = x) ∧ (∀ y, p = Sum.inr y → c.2 = y)
  -- la construction, point après point
  obtain ⟨f, hf⟩ : ∃ f : L ⊕ M → L × M, ∀ p,
      (∃ c, Bon p c ∧ (∀ i, Compatible (u i, v i) c) ∧ ∀ q, j q < j p → Compatible (f q) c) →
      Bon p (f p) ∧ (∀ i, Compatible (u i, v i) (f p)) ∧
        ∀ q, j q < j p → Compatible (f q) (f p) := by
    let F : ∀ p : L ⊕ M, (∀ q, j q < j p → L × M) → L × M := fun p g =>
      if h : ∃ c, Bon p c ∧ (∀ i, Compatible (u i, v i) c) ∧ ∀ q (hq : j q < j p),
        Compatible (g q hq) c then Classical.choose h else (x0, y0)
    refine ⟨wf.fix F, fun p hp => ?_⟩
    have h1 : wf.fix F p = Classical.choose hp := by
      rw [wf.fix_eq F p]
      exact dite_eq_left hp
    rw [h1]
    exact Classical.choose_spec hp
  have key : ∀ p, Bon p (f p) ∧ (∀ i, Compatible (u i, v i) (f p)) ∧
      ∀ q, j q < j p → Compatible (f q) (f p) := by
    intro p
    induction p using wf.induction with
    | _ p ih =>
      apply hf
      let S : Set (L × M) := Set.range (fun i => (u i, v i)) ∪ f '' {q | j q < j p}
      have : Small.{0} {q | j q < j p} := by
        refine small_of_injective (β := Set.Iio (j p)) (f := fun q => ⟨j q.1, q.2⟩) ?_
        intro q q' h
        exact Subtype.ext (j.injective (congrArg Subtype.val h))
      have : Small.{0} S := inferInstanceAs (Small.{0}
        (Set.range (fun i => (u i, v i)) ∪ f '' {q | j q < j p} : Set (L × M)))
      have hS : ∀ c ∈ S, ∀ d ∈ S, Compatible c d := by
        rintro c (⟨i, rfl⟩ | ⟨q, hq, rfl⟩) d (⟨i', rfl⟩ | ⟨q', hq', rfl⟩)
        · exact ⟨huv i i', huv i' i⟩
        · exact (ih q' hq').2.1 i
        · exact compatible_symm ((ih q hq).2.1 i')
        · rcases lt_trichotomy (j q) (j q') with h | h | h
          · exact (ih q' hq').2.2 q h
          · rw [j.injective h]
            exact compatible_refl _
          · exact compatible_symm ((ih q hq).2.2 q' h)
      rcases p with x | y
      · obtain ⟨y, hy⟩ := placer hM S hS x
        refine ⟨(x, y), ⟨fun x' h => Sum.inl.inj h, fun y' h => ?_⟩, fun i => ?_, fun q hq => ?_⟩
        · exact absurd h (by simp)
        · exact hy _ (Or.inl ⟨i, rfl⟩)
        · exact hy _ (Or.inr ⟨q, hq, rfl⟩)
      · obtain ⟨x, hx⟩ := placer' hL S hS y
        refine ⟨(x, y), ⟨fun x' h => ?_, fun y' h => Sum.inr.inj h⟩, fun i => ?_, fun q hq => ?_⟩
        · exact absurd h (by simp)
        · exact hx _ (Or.inl ⟨i, rfl⟩)
        · exact hx _ (Or.inr ⟨q, hq, rfl⟩)
  have tous : ∀ p q, Compatible (f p) (f q) := by
    intro p q
    rcases lt_trichotomy (j p) (j q) with h | h | h
    · exact (key q).2.2 p h
    · rw [j.injective h]
      exact compatible_refl _
    · exact compatible_symm ((key p).2.2 q h)
  have h1 : ∀ x, (f (Sum.inl x)).1 = x := fun x => (key (Sum.inl x)).1.1 x rfl
  have h2 : ∀ y, (f (Sum.inr y)).2 = y := fun y => (key (Sum.inr y)).1.2 y rfl
  have hmono : StrictMono (fun x => (f (Sum.inl x)).2) := by
    intro x x' hx
    apply (tous (Sum.inl x) (Sum.inl x')).1.mp
    rw [h1, h1]
    exact hx
  have hsurj : Function.Surjective (fun x => (f (Sum.inl x)).2) := by
    intro y
    refine ⟨(f (Sum.inr y)).1, ?_⟩
    have h3 := compatible_eq (tous (Sum.inl (f (Sum.inr y)).1) (Sum.inr y)) (h1 _)
    exact h3.trans (h2 y)
  refine ⟨StrictMono.orderIsoOfSurjective _ hmono hsurj, fun i => ?_⟩
  exact (compatible_eq ((key (Sum.inl (u i))).2.1 i) (h1 _).symm).symm

end Prolongement

/-- Unicité. À l'ordre près, il n'y a qu'une seule ligne où il y ait toujours de la place,
parmi celles qui n'ont pas plus de points qu'il n'y a d'ordinaux. -/
theorem unicite {L M : Type 1} [LinearOrder L] [LinearOrder M] (hL : PlaceEntre L)
    (hM : PlaceEntre M) (pL : Nonempty (L ↪ Ordinal.{0})) (pM : Nonempty (M ↪ Ordinal.{0})) :
    Nonempty (L ≃o M) := by
  obtain ⟨φ, -⟩ := prolongement hL hM pL pM (ι := Empty) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim)
  exact ⟨φ⟩

/-- Homogénéité. Aucun point de la ligne ne se distingue des autres : une transformation de
la ligne entière qui respecte l'ordre envoie n'importe quel point sur n'importe quel autre. -/
theorem homogeneite_ligne (x y : Ligne) : ∃ φ : Ligne ≃o Ligne, φ x = y := by
  obtain ⟨φ, hφ⟩ := prolongement ligne_a_de_la_place ligne_a_de_la_place ligne_mesuree
    ligne_mesuree (ι := Unit) (fun _ => x) (fun _ => y)
    (fun _ _ => ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩)
  exact ⟨φ, hφ ()⟩

/-- Seules les relations distinguent les points : deux groupes de points marqués rangés de
la même manière ont la même place sur la ligne, si nombreux soient-ils. -/
theorem seules_les_relations {ι : Type} (u v : ι → Ligne) (huv : ∀ i j, u i < u j ↔ v i < v j) :
    ∃ φ : Ligne ≃o Ligne, ∀ i, φ (u i) = v i :=
  prolongement ligne_a_de_la_place ligne_a_de_la_place ligne_mesuree ligne_mesuree u v huv

/-- Réflexivité. Quels que soient les couteaux, chaque morceau de la ligne est semblable à la
ligne entière. -/
theorem morceau_semblable {ι : Type} (a : ι → Ligne) (x : Ligne) :
    Nonempty (Morceau a x ≃o Ligne) := by
  obtain ⟨e⟩ := ligne_mesuree
  exact unicite (morceau_est_une_ligne ligne_a_de_la_place a x) ligne_a_de_la_place
    ⟨(Function.Embedding.subtype _).trans e⟩ ⟨e⟩

end Place
