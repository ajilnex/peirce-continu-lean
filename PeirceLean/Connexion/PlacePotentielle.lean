import PeirceLean.Connexion.PlaceEtCohesion

/-!
  De la place pour toute multitude, sur une ligne qu'on ne peut jamais couper. Enquête E012.

  « They only become individual when they are separately marked on the line; and however many
  be separately marked, there is room to mark more in any multitude. » (EP 2:100)

  La place est prise ici au sens potentiel : si nombreux que soient les points déjà marqués,
  la ligne s'agrandit en une ligne de même nature, où l'on marque autant de nouveaux points
  qu'on veut entre les anciens, dans l'ordre qu'on veut. À aucun moment on ne peut la couper.
-/

open Filter TopologicalSpace

universe u

namespace PlacePotentielle

/-- Une ligne cohésive. L'identité et l'ordre de ses points sont gradués : « a = b » et « a est
avant b » prennent leurs valeurs dans une algèbre de Heyting H. -/
structure LigneCohesive (H A : Type u) [HeytingAlgebra H] [AddGroup A] where
  /-- le vrai n'est pas le faux -/
  distinguer : (⊥ : H) ≠ ⊤
  identite : Fusion.Identite H A
  avant : A → A → H
  irrefl : ∀ a, avant a a = ⊥
  trans : ∀ a b c, avant a b ⊓ avant b c ≤ avant a c
  /-- si a est avant b, tout point c est après a ou avant b -/
  compare : ∀ a b c, avant a b ≤ avant a c ⊔ avant c b
  /-- deux points sont identiques dans la mesure où aucun n'est avant l'autre -/
  serre : ∀ a b, (avant a b ⊔ avant b a)ᶜ = identite.eg a b
  /-- la ligne glisse sur elle-même sans changer -/
  glisser : ∀ a b c, avant (a + c) (b + c) = avant a b
  /-- les degrés de vérité sont d'un seul tenant -/
  connexe : ∀ u v : H, u ⊔ v = ⊤ → u ⊓ v = ⊥ → u = ⊤ ∨ v = ⊤
  /-- deux points sont toujours reliés par un troisième, qui se confond en partie avec chacun -/
  relier : ∀ x y, ∃ z, identite.eg x z ≠ ⊥ ∧ identite.eg z y ≠ ⊥
  /-- il y a de la place entre deux groupes finis de points -/
  place : ∀ s t : Finset A, (∀ a ∈ s, ∀ b ∈ t, avant a b = ⊤) →
    ∃ x, (∀ a ∈ s, avant a x = ⊤) ∧ ∀ b ∈ t, avant x b = ⊤
  /-- deux points pleinement identiques sont un seul point -/
  separe : ∀ a b, identite.eg a b = ⊤ → a = b
  /-- le segment entre deux points pleinement séparés est semblable à la ligne entière -/
  semblable : ∀ a b, avant a b = ⊤ → ∃ g : A → A, (∀ x y, avant (g x) (g y) = avant x y) ∧
    ∀ z, (∃ x, g x = z) ↔ avant a z = ⊤ ∧ avant z b = ⊤

section Proprietes

variable {H A : Type u} [HeytingAlgebra H] [AddGroup A]

/-- Une ligne cohésive ne se coupe pas. -/
theorem indivisible (L : LigneCohesive H A) : Cohesion.Indivisible L.identite :=
  Cohesion.indivisible_si_relies _ L.connexe L.relier

/-- Des points marqués, pleinement l'un avant l'autre, sont pleinement distincts. -/
theorem marques_distinctes (L : LigneCohesive H A) {a b : A} (h : L.avant a b = ⊤) :
    L.identite.eg a b = ⊥ := by
  rw [← L.serre, h, top_sup_eq, compl_top]

/-- Deux points ne sont pas à la fois identiques et l'un avant l'autre. -/
theorem identiques_ou_ordonnes (L : LigneCohesive H A) (a b : A) :
    L.identite.eg a b ⊓ L.avant a b = ⊥ := by
  rw [← L.serre a b, inf_comm]
  exact le_bot_iff.mp ((inf_le_inf_right _ le_sup_left).trans (inf_compl_self _).le)

/-- Dès que deux points sont marqués sur une ligne cohésive, il y a sur elle un point général,
au sens de CP 5.505 (voir `Cohesion.point_general`). -/
theorem point_general (L : LigneCohesive H A) {a b : A} (hab : L.avant a b = ⊤) :
    ∃ x y, L.avant x b = ⊤ ∧ L.avant x y ⊔ L.avant y b = ⊤ ∧ L.avant x y ≠ ⊤ ∧
      L.avant y b ≠ ⊤ ∧ L.avant x y ⊓ L.avant y b ≠ ⊥ := by
  have : Nontrivial H := ⟨⊥, ⊤, L.distinguer⟩
  exact Cohesion.point_general L.identite (indivisible L) L.avant L.irrefl L.compare
    (identiques_ou_ordonnes L) hab

/-- Règle (2) du continu parfait (CP 4.642) : tous les points se valent. N'importe quel point
prend la place de n'importe quel autre par un glissement qui conserve l'identité et l'ordre. -/
theorem homogene (L : LigneCohesive H A) (x y : A) :
    ∃ φ : A ≃ A, φ x = y ∧ ∀ a b, L.avant (φ a) (φ b) = L.avant a b ∧
      L.identite.eg (φ a) (φ b) = L.identite.eg a b := by
  refine ⟨Equiv.addRight (-x + y), ?_, fun a b => ?_⟩
  · show x + (-x + y) = y
    rw [add_neg_cancel_left]
  · have h1 : ∀ a b, L.avant (a + (-x + y)) (b + (-x + y)) = L.avant a b :=
      fun a b => L.glisser a b _
    refine ⟨h1 a b, ?_⟩
    show L.identite.eg (a + (-x + y)) (b + (-x + y)) = L.identite.eg a b
    rw [← L.serre, h1, h1, L.serre]

/-- Réflexivité : le segment compris entre deux points pleinement séparés est semblable à la
ligne entière. La correspondance conserve l'identité et l'ordre, avec leurs degrés. -/
theorem reflexif (L : LigneCohesive H A) {a b : A} (h : L.avant a b = ⊤) :
    ∃ φ : A ≃ {z // L.avant a z = ⊤ ∧ L.avant z b = ⊤},
      ∀ x y, L.avant (φ x) (φ y) = L.avant x y ∧
        L.identite.eg (φ x) (φ y) = L.identite.eg x y := by
  obtain ⟨g, h1, h2⟩ := L.semblable a b h
  have h3 : ∀ x y, L.identite.eg (g x) (g y) = L.identite.eg x y := by
    intro x y
    rw [← L.serre, h1, h1, L.serre]
  let φ₀ : A → {z // L.avant a z = ⊤ ∧ L.avant z b = ⊤} := fun x => ⟨g x, (h2 _).mp ⟨x, rfl⟩⟩
  have hφ : Function.Bijective φ₀ := by
    constructor
    · intro x y hxy
      have h4 : g x = g y := congrArg Subtype.val hxy
      apply L.separe
      rw [← h3, h4, L.identite.refl]
    · intro z
      obtain ⟨x, hx⟩ := (h2 z.1).mpr z.2
      exact ⟨x, Subtype.ext hx⟩
  exact ⟨Equiv.ofBijective φ₀ hφ, fun x y => ⟨h1 x y, h3 x y⟩⟩

/-- Entre deux groupes finis de points, on peut marquer un nombre fini de points dans l'ordre
qu'on veut. -/
theorem place_ordre_fini (L : LigneCohesive H A) {P : Type u} [LinearOrder P] (s t : Finset A)
    (h : ∀ a ∈ s, ∀ b ∈ t, L.avant a b = ⊤) (F : Finset P) :
    ∃ g : P → A, (∀ p ∈ F, ∀ q ∈ F, p < q → L.avant (g p) (g q) = ⊤) ∧
      (∀ a ∈ s, ∀ p ∈ F, L.avant a (g p) = ⊤) ∧ ∀ b ∈ t, ∀ p ∈ F, L.avant (g p) b = ⊤ := by
  classical
  induction F using Finset.induction_on_max with
  | empty =>
    exact ⟨fun _ => 0, fun p hp => absurd hp (Finset.notMem_empty p),
      fun _ _ p hp => absurd hp (Finset.notMem_empty p),
      fun _ _ p hp => absurd hp (Finset.notMem_empty p)⟩
  | insert m F hm ih =>
    obtain ⟨g, hg1, hg2, hg3⟩ := ih
    obtain ⟨x, hx1, hx2⟩ := L.place (s ∪ F.image g) t (by
      intro a ha b hb
      rcases Finset.mem_union.mp ha with ha | ha
      · exact h a ha b hb
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        exact hg3 b hb p hp)
    have hmF : ∀ p ∈ F, p ≠ m := fun p hp => ne_of_lt (hm p hp)
    refine ⟨Function.update g m x, ?_, ?_, ?_⟩
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with hp | hp
      · rcases Finset.mem_insert.mp hq with hq | hq
        · rw [hp, hq] at hpq
          exact absurd hpq (lt_irrefl _)
        · rw [hp] at hpq
          exact absurd (hm q hq) (not_lt.mpr hpq.le)
      · rcases Finset.mem_insert.mp hq with hq | hq
        · rw [hq, Function.update_self, Function.update_of_ne (hmF p hp)]
          exact hx1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
        · rw [Function.update_of_ne (hmF p hp), Function.update_of_ne (hmF q hq)]
          exact hg1 p hp q hq hpq
    · intro a ha p hp
      rcases Finset.mem_insert.mp hp with hp | hp
      · rw [hp, Function.update_self]
        exact hx1 a (Finset.mem_union_left _ ha)
      · rw [Function.update_of_ne (hmF p hp)]
        exact hg2 a ha p hp
    · intro b hb p hp
      rcases Finset.mem_insert.mp hp with hp | hp
      · rw [hp, Function.update_self]
        exact hx2 b hb
      · rw [Function.update_of_ne (hmF p hp)]
        exact hg3 b hb p hp

/-- Des étages en nombre quelconque, pris à la limite selon un ultrafiltre, forment encore une
ligne cohésive. -/
noncomputable def limite (L : LigneCohesive H A) {I : Type u} (U : Ultrafilter I) :
    LigneCohesive (Germ (U : Filter I) H) (Germ (U : Filter I) A) where
  distinguer h := by
    have h1 : (Germ.ofFun (fun _ => ⊥) : Germ (U : Filter I) H) = ⊤ := h
    obtain ⟨i, hi⟩ := ((germe_vrai _ _).mp h1).exists
    exact L.distinguer hi
  identite :=
    { eg := Germ.map₂ L.identite.eg
      refl := fun a => by
        refine Germ.inductionOn a fun f => ?_
        show (Germ.ofFun (fun i => L.identite.eg (f i) (f i)) : Germ (U : Filter I) H) = ⊤
        exact (germe_vrai _ _).mpr (Eventually.of_forall fun i => L.identite.refl (f i))
      symm := fun a b => by
        refine Germ.inductionOn₂ a b fun f g => ?_
        show (Germ.ofFun (fun i => L.identite.eg (f i) (g i)) : Germ (U : Filter I) H) =
          Germ.ofFun fun i => L.identite.eg (g i) (f i)
        exact Germ.coe_eq.mpr (Eventually.of_forall fun i => L.identite.symm (f i) (g i))
      trans := fun a b c => by
        refine Germ.inductionOn₃ a b c fun f g h => ?_
        show ∀ᶠ i in (U : Filter I), L.identite.eg (f i) (g i) ⊓ L.identite.eg (g i) (h i) ≤
          L.identite.eg (f i) (h i)
        exact Eventually.of_forall fun i => L.identite.trans (f i) (g i) (h i) }
  avant := Germ.map₂ L.avant
  irrefl a := by
    refine Germ.inductionOn a fun f => ?_
    show (Germ.ofFun (fun i => L.avant (f i) (f i)) : Germ (U : Filter I) H) = ⊥
    exact (germe_faux _ _).mpr (Eventually.of_forall fun i => L.irrefl (f i))
  trans a b c := by
    refine Germ.inductionOn₃ a b c fun f g h => ?_
    show ∀ᶠ i in (U : Filter I), L.avant (f i) (g i) ⊓ L.avant (g i) (h i) ≤ L.avant (f i) (h i)
    exact Eventually.of_forall fun i => L.trans (f i) (g i) (h i)
  compare a b c := by
    refine Germ.inductionOn₃ a b c fun f g h => ?_
    show ∀ᶠ i in (U : Filter I), L.avant (f i) (g i) ≤ L.avant (f i) (h i) ⊔ L.avant (h i) (g i)
    exact Eventually.of_forall fun i => L.compare (f i) (g i) (h i)
  serre a b := by
    refine Germ.inductionOn₂ a b fun f g => ?_
    show (Germ.ofFun (fun i => (L.avant (f i) (g i) ⊔ L.avant (g i) (f i))ᶜ) :
      Germ (U : Filter I) H) = Germ.ofFun fun i => L.identite.eg (f i) (g i)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i => L.serre (f i) (g i))
  glisser a b c := by
    refine Germ.inductionOn₃ a b c fun f g h => ?_
    show (Germ.ofFun (fun i => L.avant (f i + h i) (g i + h i)) : Germ (U : Filter I) H) =
      Germ.ofFun fun i => L.avant (f i) (g i)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i => L.glisser (f i) (g i) (h i))
  connexe u v := by
    refine Germ.inductionOn₂ u v fun f g h1 h2 => ?_
    have h1' : (Germ.ofFun (fun i => f i ⊔ g i) : Germ (U : Filter I) H) = ⊤ := h1
    have h2' : (Germ.ofFun (fun i => f i ⊓ g i) : Germ (U : Filter I) H) = ⊥ := h2
    have h3 : ∀ᶠ i in (U : Filter I), f i = ⊤ ∨ g i = ⊤ := by
      filter_upwards [(germe_vrai _ _).mp h1', (germe_faux _ _).mp h2'] with i hi1 hi2
      exact L.connexe _ _ hi1 hi2
    rcases Ultrafilter.eventually_or.mp h3 with h | h
    · exact Or.inl ((germe_vrai _ _).mpr h)
    · exact Or.inr ((germe_vrai _ _).mpr h)
  relier x y := by
    refine Germ.inductionOn₂ x y fun f g => ?_
    choose h h1 h2 using fun i => L.relier (f i) (g i)
    refine ⟨Germ.ofFun h, fun h0 => ?_, fun h0 => ?_⟩
    · have h0' : (Germ.ofFun (fun i => L.identite.eg (f i) (h i)) : Germ (U : Filter I) H) = ⊥ :=
        h0
      obtain ⟨i, hi⟩ := ((germe_faux _ _).mp h0').exists
      exact h1 i hi
    · have h0' : (Germ.ofFun (fun i => L.identite.eg (h i) (g i)) : Germ (U : Filter I) H) = ⊥ :=
        h0
      obtain ⟨i, hi⟩ := ((germe_faux _ _).mp h0').exists
      exact h2 i hi
  place s t h := by
    classical
    have hrep : ∀ p : Germ (U : Filter I) A,
        ∃ f : I → A, (Germ.ofFun f : Germ (U : Filter I) A) = p :=
      fun p => Germ.inductionOn p fun f => ⟨f, rfl⟩
    choose ρ hρ using hrep
    have h1 : ∀ᶠ i in (U : Filter I), ∀ a ∈ s, ∀ b ∈ t, L.avant (ρ a i) (ρ b i) = ⊤ := by
      rw [Filter.eventually_all_finset]
      intro a ha
      rw [Filter.eventually_all_finset]
      intro b hb
      have h2 : Germ.map₂ L.avant (Germ.ofFun (ρ a)) (Germ.ofFun (ρ b)) =
          (⊤ : Germ (U : Filter I) H) := by
        rw [hρ, hρ]
        exact h a ha b hb
      have h3 : (Germ.ofFun (fun i => L.avant (ρ a i) (ρ b i)) : Germ (U : Filter I) H) = ⊤ := h2
      exact (germe_vrai _ _).mp h3
    have h4 : ∀ i, ∃ x, (∀ a ∈ s, ∀ b ∈ t, L.avant (ρ a i) (ρ b i) = ⊤) →
        (∀ a ∈ s, L.avant (ρ a i) x = ⊤) ∧ ∀ b ∈ t, L.avant x (ρ b i) = ⊤ := by
      intro i
      by_cases hi : ∀ a ∈ s, ∀ b ∈ t, L.avant (ρ a i) (ρ b i) = ⊤
      · obtain ⟨x, hx1, hx2⟩ := L.place (s.image fun a => ρ a i) (t.image fun b => ρ b i) (by
          intro a' ha' b' hb'
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
          exact hi a ha b hb)
        exact ⟨x, fun _ => ⟨fun a ha => hx1 _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩),
          fun b hb => hx2 _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose x hx using h4
    refine ⟨Germ.ofFun x, fun a ha => ?_, fun b hb => ?_⟩
    · have h5 : Germ.map₂ L.avant (Germ.ofFun (ρ a)) (Germ.ofFun x) =
          (⊤ : Germ (U : Filter I) H) := by
        show (Germ.ofFun (fun i => L.avant (ρ a i) (x i)) : Germ (U : Filter I) H) = ⊤
        apply (germe_vrai _ _).mpr
        filter_upwards [h1] with i hi
        exact (hx i hi).1 a ha
      rw [hρ] at h5
      exact h5
    · have h5 : Germ.map₂ L.avant (Germ.ofFun x) (Germ.ofFun (ρ b)) =
          (⊤ : Germ (U : Filter I) H) := by
        show (Germ.ofFun (fun i => L.avant (x i) (ρ b i)) : Germ (U : Filter I) H) = ⊤
        apply (germe_vrai _ _).mpr
        filter_upwards [h1] with i hi
        exact (hx i hi).2 b hb
      rw [hρ] at h5
      exact h5
  separe a b := by
    refine Germ.inductionOn₂ a b fun f g h => ?_
    have h' : (Germ.ofFun (fun i => L.identite.eg (f i) (g i)) : Germ (U : Filter I) H) = ⊤ := h
    exact Germ.coe_eq.mpr (((germe_vrai _ _).mp h').mono fun i hi => L.separe _ _ hi)
  semblable a b := by
    classical
    refine Germ.inductionOn₂ a b fun f h hab => ?_
    have hab₀ : (Germ.ofFun (fun i => L.avant (f i) (h i)) : Germ (U : Filter I) H) = ⊤ := hab
    have hab' : ∀ᶠ i in (U : Filter I), L.avant (f i) (h i) = ⊤ := (germe_vrai _ _).mp hab₀
    have hch : ∀ i, ∃ g : A → A, (∀ x y, L.avant (g x) (g y) = L.avant x y) ∧
        (L.avant (f i) (h i) = ⊤ →
          ∀ z, (∃ x, g x = z) ↔ L.avant (f i) z = ⊤ ∧ L.avant z (h i) = ⊤) := by
      intro i
      by_cases hi : L.avant (f i) (h i) = ⊤
      · obtain ⟨g, h1, h2⟩ := L.semblable _ _ hi
        exact ⟨g, h1, fun _ => h2⟩
      · exact ⟨id, fun _ _ => rfl, fun h' => absurd h' hi⟩
    choose g hg1 hg2 using hch
    refine ⟨Germ.map' (fun k i => g i (k i))
      (fun k k' hk => hk.mono fun i hi => congrArg (g i) hi), fun x y => ?_, fun z => ?_⟩
    · refine Germ.inductionOn₂ x y fun k k' => ?_
      show (Germ.ofFun (fun i => L.avant (g i (k i)) (g i (k' i))) : Germ (U : Filter I) H) =
        Germ.ofFun fun i => L.avant (k i) (k' i)
      exact Germ.coe_eq.mpr (Eventually.of_forall fun i => hg1 i (k i) (k' i))
    · refine Germ.inductionOn z fun m => ?_
      constructor
      · rintro ⟨x, hx⟩
        revert hx
        refine Germ.inductionOn x fun k hk => ?_
        have hk₀ : (Germ.ofFun (fun i => g i (k i)) : Germ (U : Filter I) A) = Germ.ofFun m := hk
        have hk' : ∀ᶠ i in (U : Filter I), g i (k i) = m i := Germ.coe_eq.mp hk₀
        have h3 : ∀ᶠ i in (U : Filter I),
            L.avant (f i) (m i) = ⊤ ∧ L.avant (m i) (h i) = ⊤ := by
          filter_upwards [hab', hk'] with i h1 h2
          exact (hg2 i h1 (m i)).mp ⟨k i, h2⟩
        constructor
        · show (Germ.ofFun (fun i => L.avant (f i) (m i)) : Germ (U : Filter I) H) = ⊤
          exact (germe_vrai _ _).mpr (h3.mono fun i hi => hi.1)
        · show (Germ.ofFun (fun i => L.avant (m i) (h i)) : Germ (U : Filter I) H) = ⊤
          exact (germe_vrai _ _).mpr (h3.mono fun i hi => hi.2)
      · rintro ⟨h1, h2⟩
        have h1₀ : (Germ.ofFun (fun i => L.avant (f i) (m i)) : Germ (U : Filter I) H) = ⊤ := h1
        have h2₀ : (Germ.ofFun (fun i => L.avant (m i) (h i)) : Germ (U : Filter I) H) = ⊤ := h2
        have h3 : ∀ i, ∃ x, L.avant (f i) (h i) = ⊤ → L.avant (f i) (m i) = ⊤ →
            L.avant (m i) (h i) = ⊤ → g i x = m i := by
          intro i
          by_cases hi : L.avant (f i) (h i) = ⊤ ∧ L.avant (f i) (m i) = ⊤ ∧
              L.avant (m i) (h i) = ⊤
          · obtain ⟨x, hx⟩ := (hg2 i hi.1 (m i)).mpr hi.2
            exact ⟨x, fun _ _ _ => hx⟩
          · exact ⟨0, fun a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hi⟩
        choose k hk using h3
        refine ⟨Germ.ofFun k, ?_⟩
        show (Germ.ofFun (fun i => g i (k i)) : Germ (U : Filter I) A) = Germ.ofFun m
        apply Germ.coe_eq.mpr
        filter_upwards [hab', (germe_vrai _ _).mp h1₀, (germe_vrai _ _).mp h2₀] with i a1 a2 a3
        exact hk i a1 a2 a3

/-- L' agrandit L : les points et les degrés de L s'y retrouvent, avec la même identité et le
même ordre. -/
structure Agrandit {H' A' : Type u} [HeytingAlgebra H'] [AddGroup A'] (L : LigneCohesive H A)
    (L' : LigneCohesive H' A') (d : H → H') (p : A → A') : Prop where
  degres : Function.Injective d
  vrai : d ⊤ = ⊤
  faux : d ⊥ = ⊥
  points : Function.Injective p
  identite : ∀ x y, L'.identite.eg (p x) (p y) = d (L.identite.eg x y)
  avant : ∀ x y, L'.avant (p x) (p y) = d (L.avant x y)

/-- « However many be separately marked, there is room to mark more in any multitude »
(EP 2:100). Soit deux groupes de points déjà marqués, a et b, si nombreux qu'on veut, le
premier tout entier avant le second. Soit P une multitude quelconque, rangée en ordre
linéaire. La ligne s'agrandit en une ligne cohésive où l'on marque, entre a et b, autant de
points qu'il y a d'individus dans P, et dans le même ordre. -/
theorem place_pour_toute_multitude (L : LigneCohesive H A) {ι κ P : Type u} [LinearOrder P]
    (a : ι → A) (b : κ → A) (hab : ∀ i j, L.avant (a i) (b j) = ⊤) :
    ∃ (H' A' : Type u) (_ : HeytingAlgebra H') (_ : AddGroup A') (L' : LigneCohesive H' A')
      (d : H → H') (p : A → A') (f : P → A'), Agrandit L L' d p ∧
      (∀ r s, r < s → L'.avant (f r) (f s) = ⊤) ∧ (∀ i r, L'.avant (p (a i)) (f r) = ⊤) ∧
      ∀ r j, L'.avant (f r) (p (b j)) = ⊤ := by
  classical
  have hfini : ∀ F : Finset ι × Finset κ × Finset P,
      ∀ x ∈ F.1.image a, ∀ y ∈ F.2.1.image b, L.avant x y = ⊤ := by
    intro F x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact hab i j
  choose g hg1 hg2 hg3 using fun F : Finset ι × Finset κ × Finset P =>
    place_ordre_fini L (F.1.image a) (F.2.1.image b) (hfini F) F.2.2
  let U : Ultrafilter (Finset ι × Finset κ × Finset P) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset ι × Finset κ × Finset P)) ≤ atTop := Ultrafilter.of_le atTop
  have hgrand : ∀ F₀ : Finset ι × Finset κ × Finset P,
      ∀ᶠ F in (U : Filter (Finset ι × Finset κ × Finset P)), F₀ ≤ F :=
    fun F₀ => hU (eventually_ge_atTop F₀)
  refine ⟨Germ (U : Filter (Finset ι × Finset κ × Finset P)) H,
    Germ (U : Filter (Finset ι × Finset κ × Finset P)) A, inferInstance, inferInstance,
    limite L U, fun h => Germ.ofFun fun _ => h, fun x => Germ.ofFun fun _ => x,
    fun r => Germ.ofFun fun F => g F r, ⟨?_, rfl, rfl, ?_, fun _ _ => rfl, fun _ _ => rfl⟩,
    ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨_, h⟩ := (Germ.coe_eq.mp hxy).exists
    exact h
  · intro x y hxy
    obtain ⟨_, h⟩ := (Germ.coe_eq.mp hxy).exists
    exact h
  · intro r s hrs
    show (Germ.ofFun (fun F => L.avant (g F r) (g F s)) :
      Germ (U : Filter (Finset ι × Finset κ × Finset P)) H) = ⊤
    apply (germe_vrai _ _).mpr
    filter_upwards [hgrand (∅, ∅, {r, s})] with F hF
    exact hg1 F r (hF.2.2 (by simp)) s (hF.2.2 (by simp)) hrs
  · intro i r
    show (Germ.ofFun (fun F => L.avant (a i) (g F r)) :
      Germ (U : Filter (Finset ι × Finset κ × Finset P)) H) = ⊤
    apply (germe_vrai _ _).mpr
    filter_upwards [hgrand ({i}, ∅, {r})] with F hF
    exact hg2 F (a i) (Finset.mem_image.mpr ⟨i, hF.1 (by simp), rfl⟩) r (hF.2.2 (by simp))
  · intro r j
    show (Germ.ofFun (fun F => L.avant (g F r) (b j)) :
      Germ (U : Filter (Finset ι × Finset κ × Finset P)) H) = ⊤
    apply (germe_vrai _ _).mpr
    filter_upwards [hgrand (∅, {j}, {r})] with F hF
    exact hg3 F (b j) (Finset.mem_image.mpr ⟨j, hF.2.1 (by simp), rfl⟩) r (hF.2.2 (by simp))

end Proprietes

/-! ### Il existe une ligne cohésive -/

section Etage

open PlaceEtCohesion

theorem place_groupes (s t : Finset C(ℝ, ℝ)) (h : ∀ a ∈ s, ∀ b ∈ t, ∀ u, a u < b u) :
    ∃ x : C(ℝ, ℝ), (∀ a ∈ s, ∀ u, a u < x u) ∧ ∀ b ∈ t, ∀ u, x u < b u := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · rcases t.eq_empty_or_nonempty with ht | ht
    · subst hs
      subst ht
      exact ⟨0, fun a ha => absurd ha (Finset.notMem_empty a),
        fun b hb => absurd hb (Finset.notMem_empty b)⟩
    · subst hs
      have hB : Continuous fun u => t.inf' ht fun b => b u :=
        Continuous.finset_inf'_apply ht fun b _ => b.continuous
      refine ⟨⟨_, hB.sub (continuous_const (y := (1 : ℝ)))⟩,
        fun a ha => absurd ha (Finset.notMem_empty a), fun b hb u => ?_⟩
      have h1 : t.inf' ht (fun b => b u) ≤ b u := Finset.inf'_le (fun b : C(ℝ, ℝ) => b u) hb
      show t.inf' ht (fun b => b u) - 1 < b u
      linarith
  · have hA : Continuous fun u => s.sup' hs fun a => a u :=
      Continuous.finset_sup'_apply hs fun a _ => a.continuous
    rcases t.eq_empty_or_nonempty with ht | ht
    · subst ht
      refine ⟨⟨_, hA.add (continuous_const (y := (1 : ℝ)))⟩, fun a ha u => ?_,
        fun b hb => absurd hb (Finset.notMem_empty b)⟩
      have h1 : a u ≤ s.sup' hs fun a => a u := Finset.le_sup' (fun a : C(ℝ, ℝ) => a u) ha
      show a u < s.sup' hs (fun a => a u) + 1
      linarith
    · have hB : Continuous fun u => t.inf' ht fun b => b u :=
        Continuous.finset_inf'_apply ht fun b _ => b.continuous
      have hAB : ∀ u, s.sup' hs (fun a => a u) < t.inf' ht fun b => b u := by
        intro u
        rw [Finset.sup'_lt_iff]
        intro a ha
        rw [Finset.lt_inf'_iff]
        intro b hb
        exact h a ha b hb u
      refine ⟨⟨_, (hA.add hB).div_const 2⟩, fun a ha u => ?_, fun b hb u => ?_⟩
      · have h1 : a u ≤ s.sup' hs fun a => a u := Finset.le_sup' (fun a : C(ℝ, ℝ) => a u) ha
        have h2 := hAB u
        show a u < (s.sup' hs (fun a => a u) + t.inf' ht fun b => b u) / 2
        linarith
      · have h1 : t.inf' ht (fun b => b u) ≤ b u := Finset.inf'_le (fun b : C(ℝ, ℝ) => b u) hb
        have h2 := hAB u
        show (s.sup' hs (fun a => a u) + t.inf' ht fun b => b u) / 2 < b u
        linarith

/-- La droite réelle, aplatie sur le segment de -1 à 1. -/
noncomputable def aplatir (y : ℝ) : ℝ := y / (1 + |y|)

theorem aplatir_croit : StrictMono aplatir := by
  intro x y h
  have hx : 0 < 1 + |x| := by positivity
  have hy : 0 < 1 + |y| := by positivity
  show x / (1 + |x|) < y / (1 + |y|)
  rw [div_lt_div_iff₀ hx hy]
  rcases le_total 0 x with h1 | h1
  · have h2 : 0 ≤ y := h1.trans h.le
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    nlinarith
  · rcases le_total 0 y with h2 | h2
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]
      nlinarith [mul_nonneg h2 (neg_nonneg.mpr h1)]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]
      nlinarith

theorem aplatir_bornes (y : ℝ) : -1 < aplatir y ∧ aplatir y < 1 := by
  have hy : 0 < 1 + |y| := by positivity
  constructor
  · show -1 < y / (1 + |y|)
    rw [lt_div_iff₀ hy]
    linarith [neg_abs_le y]
  · show y / (1 + |y|) < 1
    rw [div_lt_iff₀ hy]
    linarith [le_abs_self y]

theorem aplatir_atteint {s : ℝ} (h1 : -1 < s) (h2 : s < 1) : aplatir (s / (1 - |s|)) = s := by
  have h : 0 < 1 - |s| := by linarith [abs_lt.mpr ⟨h1, h2⟩]
  have h3 : 1 + |s| / (1 - |s|) = 1 / (1 - |s|) := by
    rw [eq_div_iff h.ne', add_mul, div_mul_cancel₀ _ h.ne']
    ring
  show s / (1 - |s|) / (1 + |s / (1 - |s|)|) = s
  rw [abs_div, abs_of_pos h, h3, div_div_eq_mul_div, div_mul_cancel₀ _ h.ne', div_one]

theorem aplatir_continue : Continuous aplatir :=
  continuous_id.div (continuous_const.add continuous_abs) fun y =>
    ne_of_gt (by positivity : (0 : ℝ) < 1 + |y|)

/-- À un étage, le segment entre deux grandeurs séparées est semblable à la ligne entière.
La formule est donnée. -/
theorem segment_semblable (a b : C(ℝ, ℝ)) (h : ∀ t, a t < b t) :
    ∃ g : C(ℝ, ℝ) → C(ℝ, ℝ),
      (∀ x t, g x t = (a t + b t) / 2 + (b t - a t) / 2 * aplatir (x t)) ∧
      (∀ x y t, g x t < g y t ↔ x t < y t) ∧
      ∀ z, (∃ x, g x = z) ↔ (∀ t, a t < z t) ∧ ∀ t, z t < b t := by
  have hk : ∀ t, 0 < (b t - a t) / 2 := fun t => by linarith [h t]
  refine ⟨fun x => ⟨fun t => (a t + b t) / 2 + (b t - a t) / 2 * aplatir (x t),
    ((a.continuous.add b.continuous).div_const 2).add
      (((b.continuous.sub a.continuous).div_const 2).mul
        (aplatir_continue.comp x.continuous))⟩, fun _ _ => rfl, fun x y t => ?_,
    fun z => ?_⟩
  · show (a t + b t) / 2 + (b t - a t) / 2 * aplatir (x t) <
      (a t + b t) / 2 + (b t - a t) / 2 * aplatir (y t) ↔ x t < y t
    constructor
    · intro hlt
      have h1 : (b t - a t) / 2 * aplatir (x t) < (b t - a t) / 2 * aplatir (y t) := by linarith
      exact aplatir_croit.lt_iff_lt.mp (lt_of_mul_lt_mul_left h1 (hk t).le)
    · intro hlt
      have h1 := mul_lt_mul_of_pos_left (aplatir_croit hlt) (hk t)
      linarith
  · constructor
    · rintro ⟨x, rfl⟩
      constructor
      · intro t
        have h1 := mul_lt_mul_of_pos_left (aplatir_bornes (x t)).1 (hk t)
        show a t < (a t + b t) / 2 + (b t - a t) / 2 * aplatir (x t)
        linarith
      · intro t
        have h1 := mul_lt_mul_of_pos_left (aplatir_bornes (x t)).2 (hk t)
        show (a t + b t) / 2 + (b t - a t) / 2 * aplatir (x t) < b t
        linarith
    · rintro ⟨h1, h2⟩
      have hd : ∀ t, 0 < b t - a t := fun t => sub_pos.mpr (h t)
      have hs : Continuous fun t => (2 * z t - a t - b t) / (b t - a t) :=
        (((continuous_const.mul z.continuous).sub a.continuous).sub b.continuous).div
          (b.continuous.sub a.continuous) fun t => (hd t).ne'
      have hs1 : ∀ t, -1 < (2 * z t - a t - b t) / (b t - a t) := by
        intro t
        rw [lt_div_iff₀ (hd t)]
        linarith [h1 t]
      have hs2 : ∀ t, (2 * z t - a t - b t) / (b t - a t) < 1 := by
        intro t
        rw [div_lt_iff₀ (hd t)]
        linarith [h2 t]
      have hs3 : ∀ t, 1 - |(2 * z t - a t - b t) / (b t - a t)| ≠ 0 := by
        intro t
        have h3 := abs_lt.mpr ⟨hs1 t, hs2 t⟩
        exact ne_of_gt (by linarith)
      refine ⟨⟨fun t => (2 * z t - a t - b t) / (b t - a t) /
        (1 - |(2 * z t - a t - b t) / (b t - a t)|),
        hs.div (continuous_const.sub hs.abs) hs3⟩, ?_⟩
      ext t
      show (a t + b t) / 2 + (b t - a t) / 2 * aplatir ((2 * z t - a t - b t) / (b t - a t) /
        (1 - |(2 * z t - a t - b t) / (b t - a t)|)) = z t
      rw [aplatir_atteint (hs1 t) (hs2 t)]
      have h3 : (2 * z t - a t - b t) / (b t - a t) * (b t - a t) = 2 * z t - a t - b t :=
        div_mul_cancel₀ _ (hd t).ne'
      have h4 : (b t - a t) / 2 * ((2 * z t - a t - b t) / (b t - a t)) =
          (2 * z t - a t - b t) / (b t - a t) * (b t - a t) / 2 := by ring
      rw [h4, h3]
      ring

/-- L'étage de départ : les grandeurs qui varient continûment selon l'occasion, les occasions
formant elles-mêmes une droite. -/
noncomputable def etage : LigneCohesive (Opens ℝ) C(ℝ, ℝ) where
  distinguer h := by
    have h1 : (0 : ℝ) ∈ (⊥ : Opens ℝ) := by
      rw [h]
      exact Opens.mem_top 0
    exact pas_vide h1 rfl
  identite :=
    { eg := ident
      refl := ident_refl
      symm := ident_symm
      trans := ident_trans }
  avant := PlaceEtCohesion.avant
  irrefl := avant_irrefl
  trans := avant_trans
  compare := avant_compare
  serre := avant_serre
  glisser f g h := by
    apply Opens.ext
    show {t : ℝ | f t + h t < g t + h t} = {t : ℝ | f t < g t}
    ext t
    exact add_lt_add_iff_right (h t)
  connexe _ _ := occasions_connexes
  relier := recoller
  place s t h := by
    obtain ⟨x, h1, h2⟩ := place_groupes s t fun a ha b hb => (avant_top a b).mp (h a ha b hb)
    exact ⟨x, fun a ha => (avant_top a x).mpr (h1 a ha),
      fun b hb => (avant_top x b).mpr (h2 b hb)⟩
  separe f g h := by
    ext t
    have h' : ident f g = ⊤ := h
    have h1 : t ∈ ident f g := by
      rw [h']
      exact Opens.mem_top t
    have h2 : t ∈ interior {t : ℝ | f t = g t} := h1
    exact interior_subset h2
  semblable a b h := by
    obtain ⟨g, -, h1, h2⟩ := segment_semblable a b ((avant_top a b).mp h)
    refine ⟨g, fun x y => ?_, fun z => ?_⟩
    · apply Opens.ext
      show {t : ℝ | g x t < g y t} = {t : ℝ | x t < y t}
      ext t
      exact h1 x y t
    · rw [h2 z, avant_top, avant_top]

/-- En particulier, toute multitude rangée en ordre linéaire se marque sur une ligne qu'on ne
peut pas couper. -/
theorem toute_multitude_se_marque (P : Type) [LinearOrder P] :
    ∃ (H A : Type) (_ : HeytingAlgebra H) (_ : AddGroup A) (L : LigneCohesive H A) (f : P → A),
      (∀ r s, r < s → L.avant (f r) (f s) = ⊤) ∧ Cohesion.Indivisible L.identite := by
  obtain ⟨H', A', i1, i2, L', d, p, f, -, h, -, -⟩ :=
    place_pour_toute_multitude (P := P) etage (fun i : Empty => i.elim) (fun j : Empty => j.elim)
      fun i => i.elim
  exact ⟨H', A', i1, i2, L', f, h, indivisible L'⟩

end Etage

end PlacePotentielle
