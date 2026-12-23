import PeirceLean.Connexion.Cohesion

/-!
  Une ligne qui a de la place partout et qu'on ne peut pas couper. Enquête E012.

  Un point de cette ligne est une grandeur variable, prise à la limite d'une suite d'étages :
  il est donné par une suite de fonctions continues ℝ → ℝ, deux suites comptant pour la même
  si elles coïncident sur « presque tous » les étages (au sens d'un ultrafiltre non
  principal). Les degrés de vérité sont, de la même façon, des suites de parties ouvertes
  de ℝ : à un étage donné, « x = y » vaut l'ouvert des occasions autour desquelles x et y
  coïncident.
-/

open Filter TopologicalSpace

namespace PlaceEtCohesion

noncomputable section

/-! ### À un étage : les grandeurs variables -/

/-- Les occasions autour desquelles deux grandeurs coïncident. -/
def ident (f g : C(ℝ, ℝ)) : Opens ℝ := ⟨interior {t | f t = g t}, isOpen_interior⟩

/-- Les occasions où f est avant g. -/
def avant (f g : C(ℝ, ℝ)) : Opens ℝ := ⟨{t | f t < g t}, isOpen_lt f.continuous g.continuous⟩

theorem ident_refl (f : C(ℝ, ℝ)) : ident f f = ⊤ := by
  apply Opens.ext
  rw [Opens.coe_top]
  show interior {t : ℝ | f t = f t} = Set.univ
  have h : {t : ℝ | f t = f t} = Set.univ := Set.eq_univ_of_forall fun t => rfl
  rw [h, interior_univ]

theorem ident_symm (f g : C(ℝ, ℝ)) : ident f g = ident g f := by
  apply Opens.ext
  show interior {t : ℝ | f t = g t} = interior {t : ℝ | g t = f t}
  have h : {t : ℝ | f t = g t} = {t : ℝ | g t = f t} := by
    ext t
    exact eq_comm
  rw [h]

theorem ident_trans (f g h : C(ℝ, ℝ)) : ident f g ⊓ ident g h ≤ ident f h := by
  intro t ht
  have h1 : t ∈ interior {t : ℝ | f t = g t} := (Opens.mem_inf.mp ht).1
  have h2 : t ∈ interior {t : ℝ | g t = h t} := (Opens.mem_inf.mp ht).2
  show t ∈ interior {t : ℝ | f t = h t}
  rw [mem_interior_iff_mem_nhds] at h1 h2 ⊢
  filter_upwards [h1, h2] with s hs1 hs2
  exact Eq.trans hs1 hs2

theorem avant_irrefl (f : C(ℝ, ℝ)) : avant f f = ⊥ := by
  apply Opens.ext
  rw [Opens.coe_bot]
  show {t : ℝ | f t < f t} = ∅
  exact Set.eq_empty_of_forall_notMem fun t ht => lt_irrefl (f t) ht

theorem avant_trans (f g h : C(ℝ, ℝ)) : avant f g ⊓ avant g h ≤ avant f h := by
  intro t ht
  have h1 : f t < g t := (Opens.mem_inf.mp ht).1
  have h2 : g t < h t := (Opens.mem_inf.mp ht).2
  exact lt_trans h1 h2

theorem avant_compare (f g h : C(ℝ, ℝ)) : avant f g ≤ avant f h ⊔ avant h g := by
  intro t ht
  have h1 : f t < g t := ht
  rw [Opens.mem_sup]
  rcases lt_or_ge (f t) (h t) with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (lt_of_le_of_lt h2 h1)

theorem avant_serre (f g : C(ℝ, ℝ)) : (avant f g ⊔ avant g f)ᶜ = ident f g := by
  apply Opens.ext
  rw [Opens.coe_compl_eq_interior_compl, Opens.coe_sup]
  show interior ({t : ℝ | f t < g t} ∪ {t : ℝ | g t < f t})ᶜ = interior {t : ℝ | f t = g t}
  have h : ({t : ℝ | f t < g t} ∪ {t : ℝ | g t < f t})ᶜ = {t : ℝ | f t = g t} := by
    ext t
    constructor
    · intro ht
      show f t = g t
      exact le_antisymm (not_lt.mp fun h => ht (Or.inr h)) (not_lt.mp fun h => ht (Or.inl h))
    · intro ht h
      have ht' : f t = g t := ht
      rcases h with h | h
      · exact (ne_of_lt h) ht'
      · exact (ne_of_lt h) ht'.symm
  rw [h]

theorem avant_top (f g : C(ℝ, ℝ)) : avant f g = ⊤ ↔ ∀ t, f t < g t := by
  constructor
  · intro h t
    have ht : t ∈ avant f g := by
      rw [h]
      exact Opens.mem_top t
    exact ht
  · intro h
    apply Opens.ext
    rw [Opens.coe_top]
    exact Set.eq_univ_of_forall h

theorem pas_vide {U : Opens ℝ} {t : ℝ} (h : t ∈ U) : U ≠ ⊥ := by
  intro hU
  rw [hU] at h
  have h' : t ∈ ((⊥ : Opens ℝ) : Set ℝ) := h
  rw [Opens.coe_bot] at h'
  exact Set.notMem_empty t h'

/-- Deux grandeurs quelconques sont reliées par une troisième, qui se confond avec la
première à certaines occasions et avec la seconde à d'autres. -/
theorem recoller (f g : C(ℝ, ℝ)) : ∃ h : C(ℝ, ℝ), ident f h ≠ ⊥ ∧ ident h g ≠ ⊥ := by
  have hs : Continuous fun t : ℝ => max 0 (min 1 t) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hc : Continuous fun t : ℝ => (1 - max 0 (min 1 t)) * f t + max 0 (min 1 t) * g t :=
    ((continuous_const.sub hs).mul f.continuous).add (hs.mul g.continuous)
  refine ⟨⟨_, hc⟩, ?_, ?_⟩
  · refine pas_vide (t := -1) ?_
    show (-1 : ℝ) ∈ interior {t : ℝ | f t = (1 - max 0 (min 1 t)) * f t + max 0 (min 1 t) * g t}
    refine mem_interior.mpr ⟨Set.Iio 0, fun t ht => ?_, isOpen_Iio, ?_⟩
    · have ht' : t < 0 := ht
      have h1 : max 0 (min 1 t) = 0 := max_eq_left ((min_le_right _ _).trans ht'.le)
      show f t = (1 - max 0 (min 1 t)) * f t + max 0 (min 1 t) * g t
      rw [h1]
      ring
    · show (-1 : ℝ) < 0
      norm_num
  · refine pas_vide (t := 2) ?_
    show (2 : ℝ) ∈ interior {t : ℝ | (1 - max 0 (min 1 t)) * f t + max 0 (min 1 t) * g t = g t}
    refine mem_interior.mpr ⟨Set.Ioi 1, fun t ht => ?_, isOpen_Ioi, ?_⟩
    · have ht' : 1 < t := ht
      have h1 : max 0 (min 1 t) = 1 := by
        rw [min_eq_left ht'.le]
        exact max_eq_right zero_le_one
      show (1 - max 0 (min 1 t)) * f t + max 0 (min 1 t) * g t = g t
      rw [h1]
      ring
    · show (1 : ℝ) < 2
      norm_num

/-- La droite des occasions est d'un seul tenant. -/
theorem occasions_connexes {U V : Opens ℝ} (h1 : U ⊔ V = ⊤) (h2 : U ⊓ V = ⊥) :
    U = ⊤ ∨ V = ⊤ := by
  have hu : (U : Set ℝ) ∪ V = Set.univ := by rw [← Opens.coe_sup, h1, Opens.coe_top]
  have hi : (U : Set ℝ) ∩ V = ∅ := by rw [← Opens.coe_inf, h2, Opens.coe_bot]
  have hV : (U : Set ℝ)ᶜ = V := by
    ext t
    constructor
    · intro ht
      have h3 : t ∈ (U : Set ℝ) ∪ V := by
        rw [hu]
        exact Set.mem_univ t
      rcases h3 with h3 | h3
      · exact absurd h3 ht
      · exact h3
    · intro ht hU
      have h3 : t ∈ (U : Set ℝ) ∩ V := ⟨hU, ht⟩
      rw [hi] at h3
      exact Set.notMem_empty t h3
  have hclopen : IsClopen (U : Set ℝ) :=
    ⟨isOpen_compl_iff.mp (by rw [hV]; exact V.isOpen), U.isOpen⟩
  rcases isClopen_iff.mp hclopen with h | h
  · right
    apply Opens.ext
    rw [← hV, h, Opens.coe_top, Set.compl_empty]
  · left
    apply Opens.ext
    rw [h, Opens.coe_top]

/-- Entre deux groupes finis de grandeurs, dont le premier est tout entier avant le second à
toutes les occasions, il y a une grandeur. -/
theorem place_finie (N : ℕ) (a b : ℕ → C(ℝ, ℝ))
    (h : ∀ n < N, ∀ m < N, ∀ t, a n t < b m t) :
    ∃ x : C(ℝ, ℝ), (∀ n < N, ∀ t, a n t < x t) ∧ ∀ m < N, ∀ t, x t < b m t := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact ⟨0, fun n hn => absurd hn (Nat.not_lt_zero n), fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  · have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr h0⟩
    have hA : Continuous fun t => (Finset.range N).sup' hne fun n => a n t :=
      Continuous.finset_sup'_apply hne fun n _ => (a n).continuous
    have hB : Continuous fun t => (Finset.range N).inf' hne fun m => b m t :=
      Continuous.finset_inf'_apply hne fun m _ => (b m).continuous
    have hAB : ∀ t, (Finset.range N).sup' hne (fun n => a n t) <
        (Finset.range N).inf' hne fun m => b m t := by
      intro t
      rw [Finset.sup'_lt_iff]
      intro n hn
      rw [Finset.lt_inf'_iff]
      intro m hm
      exact h n (Finset.mem_range.mp hn) m (Finset.mem_range.mp hm) t
    refine ⟨⟨_, (hA.add hB).div_const 2⟩, fun n hn t => ?_, fun m hm t => ?_⟩
    · have h1 : a n t ≤ (Finset.range N).sup' hne fun n => a n t :=
        Finset.le_sup' (fun n => a n t) (Finset.mem_range.mpr hn)
      have h2 := hAB t
      show a n t < ((Finset.range N).sup' hne (fun n => a n t) +
        (Finset.range N).inf' hne fun m => b m t) / 2
      linarith
    · have h1 : (Finset.range N).inf' hne (fun m => b m t) ≤ b m t :=
        Finset.inf'_le (fun m => b m t) (Finset.mem_range.mpr hm)
      have h2 := hAB t
      show ((Finset.range N).sup' hne (fun n => a n t) +
        (Finset.range N).inf' hne fun m => b m t) / 2 < b m t
      linarith

/-! ### À la limite des étages -/

/-- Les degrés de vérité. -/
abbrev Degre := Germ (hyperfilter ℕ : Filter ℕ) (Opens ℝ)

/-- Les points de la ligne. -/
abbrev Point := Germ (hyperfilter ℕ : Filter ℕ) C(ℝ, ℝ)

instance : HeytingAlgebra Degre where
  __ := (inferInstance : Lattice Degre)
  __ := (inferInstance : BoundedOrder Degre)
  himp := Germ.map₂ (· ⇨ ·)
  le_himp_iff a b c := by
    refine Germ.inductionOn₃ a b c fun f g h => ?_
    show (∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k ≤ g k ⇨ h k) ↔
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k ⊓ g k ≤ h k
    exact eventually_congr (Eventually.of_forall fun k => le_himp_iff)
  compl := Germ.map (·ᶜ)
  himp_bot a := by
    refine Germ.inductionOn a fun f => ?_
    show (Germ.ofFun (fun k => f k ⇨ ⊥) : Degre) = Germ.ofFun fun k => (f k)ᶜ
    exact Germ.coe_eq.mpr (Eventually.of_forall fun k => himp_bot (f k))

theorem degre_connexe {u v : Degre} (h1 : u ⊔ v = ⊤) (h2 : u ⊓ v = ⊥) : u = ⊤ ∨ v = ⊤ := by
  revert h1 h2
  refine Germ.inductionOn₂ u v fun f g h1 h2 => ?_
  have h1' : (Germ.ofFun (fun k => f k ⊔ g k) : Degre) = Germ.ofFun fun _ => ⊤ := h1
  have h2' : (Germ.ofFun (fun k => f k ⊓ g k) : Degre) = Germ.ofFun fun _ => ⊥ := h2
  have h1'' : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k ⊔ g k = ⊤ := Germ.coe_eq.mp h1'
  have h2'' : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k ⊓ g k = ⊥ := Germ.coe_eq.mp h2'
  have h3 : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f k = ⊤ ∨ g k = ⊤ := by
    filter_upwards [h1'', h2''] with k hk1 hk2
    exact occasions_connexes hk1 hk2
  rcases Ultrafilter.eventually_or.mp h3 with h | h
  · exact Or.inl (Germ.coe_eq.mpr h)
  · exact Or.inr (Germ.coe_eq.mpr h)

/-- L'identité des points est graduée. -/
def identite : Fusion.Identite Degre Point where
  eg := Germ.map₂ ident
  refl a := by
    refine Germ.inductionOn a fun f => ?_
    show (Germ.ofFun (fun k => ident (f k) (f k)) : Degre) = Germ.ofFun fun _ => ⊤
    exact Germ.coe_eq.mpr (Eventually.of_forall fun k => ident_refl (f k))
  symm a b := by
    refine Germ.inductionOn₂ a b fun f g => ?_
    show (Germ.ofFun (fun k => ident (f k) (g k)) : Degre) =
      Germ.ofFun fun k => ident (g k) (f k)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun k => ident_symm (f k) (g k))
  trans a b c := by
    refine Germ.inductionOn₃ a b c fun f g h => ?_
    show ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
      ident (f k) (g k) ⊓ ident (g k) (h k) ≤ ident (f k) (h k)
    exact Eventually.of_forall fun k => ident_trans (f k) (g k) (h k)

/-- L'ordre des points est gradué lui aussi. -/
def precede : Point → Point → Degre := Germ.map₂ avant

/-- Aucun point n'est avant lui-même, à aucun degré. -/
theorem precede_irrefl (a : Point) : precede a a = ⊥ := by
  refine Germ.inductionOn a fun f => ?_
  show (Germ.ofFun (fun k => avant (f k) (f k)) : Degre) = Germ.ofFun fun _ => ⊥
  exact Germ.coe_eq.mpr (Eventually.of_forall fun k => avant_irrefl (f k))

theorem precede_trans (a b c : Point) : precede a b ⊓ precede b c ≤ precede a c := by
  refine Germ.inductionOn₃ a b c fun f g h => ?_
  show ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
    avant (f k) (g k) ⊓ avant (g k) (h k) ≤ avant (f k) (h k)
  exact Eventually.of_forall fun k => avant_trans (f k) (g k) (h k)

/-- C'est un ordre linéaire, au sens intuitionniste : si a est avant b, tout point c est
après a ou avant b. -/
theorem precede_compare (a b c : Point) : precede a b ≤ precede a c ⊔ precede c b := by
  refine Germ.inductionOn₃ a b c fun f g h => ?_
  show ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
    avant (f k) (g k) ≤ avant (f k) (h k) ⊔ avant (h k) (g k)
  exact Eventually.of_forall fun k => avant_compare (f k) (g k) (h k)

/-- Et deux points sont identiques dans la mesure où aucun n'est avant l'autre. -/
theorem precede_serre (a b : Point) : (precede a b ⊔ precede b a)ᶜ = identite.eg a b := by
  refine Germ.inductionOn₂ a b fun f g => ?_
  show (Germ.ofFun (fun k => (avant (f k) (g k) ⊔ avant (g k) (f k))ᶜ) : Degre) =
    Germ.ofFun fun k => ident (f k) (g k)
  exact Germ.coe_eq.mpr (Eventually.of_forall fun k => avant_serre (f k) (g k))

theorem precede_top (f g : ℕ → C(ℝ, ℝ)) :
    precede (Germ.ofFun f) (Germ.ofFun g) = ⊤ ↔
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ∀ t, f k t < g k t := by
  have h1 : precede (Germ.ofFun f) (Germ.ofFun g) = ⊤ ↔
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), avant (f k) (g k) = ⊤ := by
    constructor
    · intro h
      have h' : (Germ.ofFun (fun k => avant (f k) (g k)) : Degre) = Germ.ofFun fun _ => ⊤ := h
      exact Germ.coe_eq.mp h'
    · intro h
      show (Germ.ofFun (fun k => avant (f k) (g k)) : Degre) = Germ.ofFun fun _ => ⊤
      exact Germ.coe_eq.mpr h
  rw [h1]
  exact eventually_congr (Eventually.of_forall fun k => avant_top (f k) (g k))

/-- De la place. Entre deux groupes dénombrables de points, dont le premier est tout entier
avant le second, il y a encore un point. En particulier, il y en a un entre toutes les
approximations d'une série convergente et sa limite (NEM 3:94). -/
theorem place_denombrable (a b : ℕ → Point) (h : ∀ n m, precede (a n) (b m) = ⊤) :
    ∃ x, (∀ n, precede (a n) x = ⊤) ∧ ∀ m, precede x (b m) = ⊤ := by
  classical
  have hrep : ∀ p : Point, ∃ f : ℕ → C(ℝ, ℝ), (Germ.ofFun f : Point) = p := fun p =>
    Germ.inductionOn p fun f => ⟨f, rfl⟩
  choose α hα using fun n => hrep (a n)
  choose β hβ using fun m => hrep (b m)
  have h' : ∀ n m, ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ∀ t, α n k t < β m k t := by
    intro n m
    apply (precede_top _ _).mp
    rw [hα, hβ]
    exact h n m
  let G : ℕ → ℕ → Prop := fun k N => ∀ n < N, ∀ m < N, ∀ t, α n k t < β m k t
  let N : ℕ → ℕ := fun k => Nat.findGreatest (G k) k
  have hN : ∀ k, G k (N k) := fun k =>
    Nat.findGreatest_spec (P := G k) (Nat.zero_le k) fun n hn => absurd hn (Nat.not_lt_zero n)
  have hbig : ∀ n, ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), n < N k := by
    intro n
    have h1 : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ∀ i ∈ Set.Iio (n + 1),
        ∀ j ∈ Set.Iio (n + 1), ∀ t, α i k t < β j k t := by
      rw [eventually_all_finite (Set.finite_Iio (n + 1))]
      intro i _
      rw [eventually_all_finite (Set.finite_Iio (n + 1))]
      intro j _
      exact h' i j
    have h2 : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), n + 1 ≤ k :=
      Eventually.filter_mono Nat.hyperfilter_le_atTop (eventually_ge_atTop (n + 1))
    filter_upwards [h1, h2] with k hk1 hk2
    exact Nat.lt_of_succ_le
      (Nat.le_findGreatest (P := G k) hk2 fun i hi j hj => hk1 i hi j hj)
  choose x hx1 hx2 using fun k =>
    place_finie (N k) (fun n => α n k) (fun m => β m k) (hN k)
  refine ⟨Germ.ofFun x, fun n => ?_, fun m => ?_⟩
  · rw [← hα n]
    apply (precede_top _ _).mpr
    filter_upwards [hbig n] with k hk
    exact hx1 k n hk
  · rw [← hβ m]
    apply (precede_top _ _).mpr
    filter_upwards [hbig m] with k hk
    exact hx2 k m hk

theorem relier (x y : Point) : ∃ z, identite.eg x z ≠ ⊥ ∧ identite.eg z y ≠ ⊥ := by
  refine Germ.inductionOn₂ x y fun f g => ?_
  choose h h1 h2 using fun k => recoller (f k) (g k)
  refine ⟨Germ.ofFun h, fun h0 => ?_, fun h0 => ?_⟩
  · have h0' : (Germ.ofFun (fun k => ident (f k) (h k)) : Degre) = Germ.ofFun fun _ => ⊥ := h0
    have h3 : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ident (f k) (h k) = ⊥ := Germ.coe_eq.mp h0'
    obtain ⟨k, hk⟩ := h3.exists
    exact h1 k hk
  · have h0' : (Germ.ofFun (fun k => ident (h k) (g k)) : Degre) = Germ.ofFun fun _ => ⊥ := h0
    have h3 : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ident (h k) (g k) = ⊥ := Germ.coe_eq.mp h0'
    obtain ⟨k, hk⟩ := h3.exists
    exact h2 k hk

/-- Pas de coupure. On ne peut pas répartir les points de cette ligne en deux
sous-collections, sans reste et sans partage. -/
theorem indivisible : Cohesion.Indivisible identite := by
  intro P Q hP hQ htop hbot
  have dich : ∀ x, P x = ⊤ ∨ Q x = ⊤ := fun x => degre_connexe (htop x) (hbot x)
  by_contra hno
  rw [not_or] at hno
  push Not at hno
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hno
  have hQx : Q x = ⊤ := (dich x).resolve_left hx
  have hPy : P y = ⊤ := (dich y).resolve_right hy
  obtain ⟨z, hz1, hz2⟩ := relier x y
  have h1 : identite.eg x z ≤ Q z := by
    have h := hQ x z
    rwa [hQx, top_inf_eq] at h
  have h2 : identite.eg z y ≤ P z := by
    have h := hP y z
    rwa [hPy, top_inf_eq, identite.symm y z] at h
  have h3 := hbot z
  rcases dich z with h | h
  · apply hz1
    rw [h, top_inf_eq] at h3
    rw [h3] at h1
    exact le_bot_iff.mp h1
  · apply hz2
    rw [h, inf_top_eq] at h3
    rw [h3] at h2
    exact le_bot_iff.mp h2

/-- Les deux demandes de Peirce dans le manuscrit 28 (NEM 3:94-95) sont compatibles, une fois
l'identité des points graduée : il y a toujours de la place entre une suite et sa limite, et
la ligne ne se coupe pas. -/
theorem place_et_cohesion :
    (∀ a b : ℕ → Point, (∀ n m, precede (a n) (b m) = ⊤) →
      ∃ x, (∀ n, precede (a n) x = ⊤) ∧ ∀ m, precede x (b m) = ⊤) ∧
    Cohesion.Indivisible identite :=
  ⟨place_denombrable, indivisible⟩

/-- La ligne n'est pas réduite à un point. -/
theorem deux_points : ∃ a b : Point, identite.eg a b ≠ ⊤ := by
  refine ⟨Germ.ofFun fun _ => ContinuousMap.const ℝ 0, Germ.ofFun fun _ => ContinuousMap.const ℝ 1,
    fun h => ?_⟩
  have h' : (Germ.ofFun (fun _ : ℕ => ident (ContinuousMap.const ℝ 0) (ContinuousMap.const ℝ 1)) :
      Degre) = Germ.ofFun fun _ => ⊤ := h
  have h3 : ∀ᶠ _k in (hyperfilter ℕ : Filter ℕ),
      ident (ContinuousMap.const ℝ 0) (ContinuousMap.const ℝ 1) = ⊤ := Germ.coe_eq.mp h'
  obtain ⟨_, hk⟩ := h3.exists
  have h4 : (0 : ℝ) ∈ ident (ContinuousMap.const ℝ 0) (ContinuousMap.const ℝ 1) := by
    rw [hk]
    exact Opens.mem_top 0
  have h5 : (0 : ℝ) ∈ interior {t : ℝ | ContinuousMap.const ℝ (0 : ℝ) t =
      ContinuousMap.const ℝ (1 : ℝ) t} := h4
  have h6 : (0 : ℝ) ∈ {t : ℝ | ContinuousMap.const ℝ (0 : ℝ) t =
      ContinuousMap.const ℝ (1 : ℝ) t} := interior_subset h5
  have h7 : (0 : ℝ) = 1 := h6
  exact zero_ne_one h7

/-- Donc le tiers exclu n'y vaut pas pour l'identité des points : il y a deux points dont on
ne peut pas dire qu'ils sont ou bien identiques, ou bien distincts. -/
theorem points_sans_tiers_exclu :
    ∃ x y : Point, identite.eg x y ⊔ (identite.eg x y)ᶜ ≠ ⊤ := by
  obtain ⟨a, b, hab⟩ := deux_points
  exact Cohesion.cohesion_sans_tiers_exclu identite indivisible hab

end

end PlaceEtCohesion
