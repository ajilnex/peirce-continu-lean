import PeirceLean.Place.Insertion

/-!
  Une ligne où il y a toujours de la place. Enquête E011.
-/

namespace Place

noncomputable section

/-- Un point de la ligne est une suite de signes −, 0, + indexée par les ordinaux, et nulle
à partir d'un certain rang. Les points sont rangés dans l'ordre du dictionnaire. -/
def Ligne : Type 1 :=
  {x : Lex (Ordinal.{0} → SignType) // ∃ α : Ordinal.{0}, ∀ β, α ≤ β → x β = 0}

instance : LinearOrder Ligne :=
  inferInstanceAs (LinearOrder {x : Lex (Ordinal.{0} → SignType) //
    ∃ α : Ordinal.{0}, ∀ β, α ≤ β → x β = 0})

/-- Le signe de rang β du point x. -/
def Ligne.signe (x : Ligne) (β : Ordinal.{0}) : SignType := x.1 β

theorem Ligne.ext_signe {x y : Ligne} (h : ∀ β, x.signe β = y.signe β) : x = y :=
  Subtype.ext (funext h)

theorem ligne_lt_iff (x y : Ligne) :
    x < y ↔ ∃ γ, (∀ δ < γ, x.signe δ = y.signe δ) ∧ x.signe γ < y.signe γ := Iff.rfl

/-- Entre deux groupes de points de la ligne, si nombreux soient-ils, il y a toujours de la
place pour un autre point. -/
theorem ligne_a_de_la_place : PlaceEntre Ligne := by
  classical
  intro ι κ a b hab
  -- un rang α à partir duquel tous ces points sont nuls
  choose ra hra using fun i => (a i).2
  choose rb hrb using fun j => (b j).2
  obtain ⟨α, hαa, hαb⟩ : ∃ α : Ordinal.{0}, (∀ i, ra i ≤ α) ∧ (∀ j, rb j ≤ α) :=
    ⟨max (⨆ i, ra i) (⨆ j, rb j), fun i => (Ordinal.le_iSup ra i).trans (le_max_left _ _),
      fun j => (Ordinal.le_iSup rb j).trans (le_max_right _ _)⟩
  have ha0 : ∀ i β, α ≤ β → (a i).signe β = 0 := fun i β h => hra i β ((hαa i).trans h)
  have hb0 : ∀ j β, α ≤ β → (b j).signe β = 0 := fun j β h => hrb j β ((hαb j).trans h)
  -- la plus petite suite s que les points a i ne dépassent pas
  have wf : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop) := wellFounded_lt
  obtain ⟨s, hs⟩ : ∃ s : Ordinal.{0} → SignType, ∀ β, s β =
      if ∃ i, (∀ δ < β, (a i).signe δ = s δ) ∧ (a i).signe β = 1 then 1
      else if ∃ i, (∀ δ < β, (a i).signe δ = s δ) ∧ (a i).signe β = 0 then 0 else -1 := by
    let F : ∀ β : Ordinal.{0}, (∀ δ, δ < β → SignType) → SignType := fun β g =>
      if ∃ i, (∀ δ (h : δ < β), (a i).signe δ = g δ h) ∧ (a i).signe β = 1 then 1
      else if ∃ i, (∀ δ (h : δ < β), (a i).signe δ = g δ h) ∧ (a i).signe β = 0 then 0 else -1
    exact ⟨wf.fix F, fun β => wf.fix_eq F β⟩
  have hs1 : ∀ β i, (∀ δ < β, (a i).signe δ = s δ) → (a i).signe β ≤ s β := by
    intro β i hi
    rw [hs β]
    split_ifs with h1 h2
    · exact SignType.le_one _
    · exact SignType.nonpos_iff_ne_one.mpr fun h => h1 ⟨i, hi, h⟩
    · rcases SignType.trichotomy ((a i).signe β) with h | h | h
      · exact h.le
      · exact absurd ⟨i, hi, h⟩ h2
      · exact absurd ⟨i, hi, h⟩ h1
  have hs2 : ∀ β, (∃ i, ∀ δ < β, (a i).signe δ = s δ) →
      ∃ i, (∀ δ < β, (a i).signe δ = s δ) ∧ (a i).signe β = s β := by
    rintro β ⟨i, hi⟩
    rw [hs β]
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · refine ⟨i, hi, ?_⟩
      rcases SignType.trichotomy ((a i).signe β) with h | h | h
      · exact h
      · exact absurd ⟨i, hi, h⟩ h2
      · exact absurd ⟨i, hi, h⟩ h1
  have hs3 : ∀ β, (¬ ∃ i, ∀ δ < β, (a i).signe δ = s δ) → s β = -1 := by
    intro β h
    have h1 : ¬ ∃ i, (∀ δ < β, (a i).signe δ = s δ) ∧ (a i).signe β = 1 :=
      fun ⟨i, hi, _⟩ => h ⟨i, hi⟩
    have h2 : ¬ ∃ i, (∀ δ < β, (a i).signe δ = s δ) ∧ (a i).signe β = 0 :=
      fun ⟨i, hi, _⟩ => h ⟨i, hi⟩
    rw [hs β]
    simp only [h1, h2]
    simp
  -- une suite est égale à s avant α, ou en diffère une première fois avant α
  have diff : ∀ y : Ordinal.{0} → SignType, (∀ δ < α, y δ = s δ) ∨
      ∃ γ < α, (∀ δ < γ, y δ = s δ) ∧ y γ ≠ s γ := by
    intro y
    by_cases h : ∀ δ < α, y δ = s δ
    · exact Or.inl h
    · right
      push_neg at h
      obtain ⟨δ0, hδ0, hne0⟩ := h
      obtain ⟨γ, ⟨hγ, hne⟩, hmin⟩ := wf.has_min {γ | γ < α ∧ y γ ≠ s γ} ⟨δ0, hδ0, hne0⟩
      refine ⟨γ, hγ, fun δ hδ => ?_, hne⟩
      by_contra h'
      exact hmin δ ⟨hδ.trans hγ, h'⟩ hδ
  have hA : ∀ i, (∀ δ < α, (a i).signe δ = s δ) ∨
      ∃ γ < α, (∀ δ < γ, (a i).signe δ = s δ) ∧ (a i).signe γ < s γ := by
    intro i
    rcases diff (a i).signe with h | ⟨γ, hγ, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨γ, hγ, h1, lt_of_le_of_ne (hs1 γ i h1) h2⟩
  have hB : ∀ j, (∀ δ < α, (b j).signe δ = s δ) ∨
      ∃ γ < α, (∀ δ < γ, (b j).signe δ = s δ) ∧ s γ < (b j).signe γ := by
    intro j
    rcases diff (b j).signe with h | ⟨γ, hγ, h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨γ, hγ, h1, lt_of_le_of_ne ?_ (Ne.symm h2)⟩
      by_cases h : ∃ i, ∀ δ < γ, (a i).signe δ = s δ
      · obtain ⟨i, hi1, hi2⟩ := hs2 γ h
        obtain ⟨ε, hε1, hε2⟩ := (ligne_lt_iff _ _).mp (hab i j)
        rcases lt_trichotomy ε γ with h' | h' | h'
        · exact absurd ((hi1 ε h').trans (h1 ε h').symm) (ne_of_lt hε2)
        · subst h'
          rw [← hi2]
          exact hε2.le
        · rw [← hi2]
          exact (hε1 γ h').le
      · rw [hs3 γ h]
        exact SignType.neg_one_le _
  have excl : ∀ i j, (∀ δ < α, (a i).signe δ = s δ) → ¬ ∀ δ < α, (b j).signe δ = s δ := by
    intro i j h1 h2
    obtain ⟨ε, -, hε⟩ := (ligne_lt_iff _ _).mp (hab i j)
    rcases lt_or_ge ε α with h | h
    · rw [h1 ε h, h2 ε h] at hε
      exact lt_irrefl _ hε
    · rw [ha0 i ε h, hb0 j ε h] at hε
      exact lt_irrefl _ hε
  -- le nouveau point : s jusqu'à α, puis un signe e au rang α
  obtain ⟨e, he1, he2⟩ : ∃ e : SignType, ((∃ i, ∀ δ < α, (a i).signe δ = s δ) → e = 1) ∧
      ((¬ ∃ i, ∀ δ < α, (a i).signe δ = s δ) → e = -1) := by
    by_cases h : ∃ i, ∀ δ < α, (a i).signe δ = s δ
    · exact ⟨1, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨-1, fun h' => absurd h' h, fun _ => rfl⟩
  let x : Ligne := ⟨toLex fun β => if β < α then s β else if β = α then e else 0,
    Order.succ α, fun β hβ => by
      have h1 : α < β := Order.succ_le_iff.mp hβ
      show (if β < α then s β else if β = α then e else 0) = 0
      simp [not_lt.mpr h1.le, h1.ne']⟩
  have hx1 : ∀ β < α, x.signe β = s β := by
    intro β hβ
    show (if β < α then s β else if β = α then e else 0) = s β
    simp [hβ]
  have hx2 : x.signe α = e := by
    show (if α < α then s α else if α = α then e else 0) = e
    simp
  refine ⟨x, fun i => (ligne_lt_iff _ _).mpr ?_, fun j => (ligne_lt_iff _ _).mpr ?_⟩
  · rcases hA i with h | ⟨γ, hγ, h1, h2⟩
    · refine ⟨α, fun δ hδ => (h δ hδ).trans (hx1 δ hδ).symm, ?_⟩
      rw [hx2, he1 ⟨i, h⟩, ha0 i α le_rfl]
      decide
    · refine ⟨γ, fun δ hδ => (h1 δ hδ).trans (hx1 δ (hδ.trans hγ)).symm, ?_⟩
      rw [hx1 γ hγ]
      exact h2
  · rcases hB j with h | ⟨γ, hγ, h1, h2⟩
    · refine ⟨α, fun δ hδ => (hx1 δ hδ).trans (h δ hδ).symm, ?_⟩
      rw [hx2, he2 (fun ⟨i, hi⟩ => excl i j hi h), hb0 j α le_rfl]
      decide
    · refine ⟨γ, fun δ hδ => (hx1 δ (hδ.trans hγ)).trans (h1 δ hδ).symm, ?_⟩
      rw [hx1 γ hγ]
      exact h2

/-- La ligne n'a pas plus de points qu'il n'y a d'ordinaux. -/
theorem ligne_mesuree : Nonempty (Ligne ↪ Ordinal.{0}) := by
  choose r hr using fun x : Ligne => x.2
  refine existe_rang_etages r fun α => ?_
  refine small_of_injective (β := Set.Iio α → SignType) (f := fun x β => x.1.signe β.1) ?_
  intro x y hxy
  apply Subtype.ext
  apply Ligne.ext_signe
  intro β
  rcases lt_or_ge β α with h | h
  · exact congrFun hxy ⟨β, h⟩
  · have hx : r x.1 = α := x.2
    have hy : r y.1 = α := y.2
    exact (hr x.1 β (hx.le.trans h)).trans (hr y.1 β (hy.le.trans h)).symm

end

end Place
