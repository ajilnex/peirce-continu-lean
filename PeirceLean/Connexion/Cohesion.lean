import PeirceLean.Identite.Fusion

/-!
  Ce que l'impossibilité de couper impose à l'identité des points. Enquête E012.
-/

namespace Cohesion

open Fusion

variable {H : Type*} [HeytingAlgebra H] {A : Type*}

/-- Une collection à identité graduée est indivisible si on ne peut pas la répartir en deux
sous-collections, sans reste et sans partage, à moins que l'une des deux soit tout. -/
def Indivisible (I : Identite H A) : Prop :=
  ∀ P Q : A → H, Respecte I P → Respecte I Q → (∀ x, P x ⊔ Q x = ⊤) → (∀ x, P x ⊓ Q x = ⊥) →
    (∀ x, P x = ⊤) ∨ ∀ x, Q x = ⊤

/-- Une notion plus faible, qui suffit à presque tout ce qui suit. Une collection est inséparable
si aucune répartition en deux sous-collections, sans reste et sans partage, ne sépare deux
individus : ils vont tous du même côté, au même degré. -/
def Inseparable (I : Identite H A) : Prop :=
  ∀ P Q : A → H, Respecte I P → Respecte I Q → (∀ x, P x ⊔ Q x = ⊤) → (∀ x, P x ⊓ Q x = ⊥) →
    ∀ x y, P x = P y

theorem indivisible_inseparable (I : Identite H A) (hI : Indivisible I) : Inseparable I := by
  intro P Q hP hQ h1 h2 x y
  rcases hI P Q hP hQ h1 h2 with h | h
  · rw [h x, h y]
  · have h3 : ∀ z, P z = ⊥ := by
      intro z
      have h4 := h2 z
      rwa [h z, inf_top_eq] at h4
    rw [h3 x, h3 y]

/-- Le contraire d'un prédicat qui respecte l'identité la respecte aussi. -/
theorem compl_respecte (I : Identite H A) {P : A → H} (hP : Respecte I P) :
    Respecte I (fun x => (P x)ᶜ) := by
  intro x y
  show (P x)ᶜ ⊓ I.eg x y ≤ (P y)ᶜ
  rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  have h1 : (P x)ᶜ ⊓ I.eg x y ⊓ P y ≤ P x := by
    refine le_trans (le_inf inf_le_right ?_) (hP y x)
    rw [I.symm y x]
    exact inf_le_left.trans inf_le_right
  have h2 : (P x)ᶜ ⊓ I.eg x y ⊓ P y ≤ (P x)ᶜ := inf_le_left.trans inf_le_left
  exact (le_inf h1 h2).trans (inf_compl_self _).le

/-- Aucune qualité tranchée ne distingue deux individus d'une collection inséparable : une
qualité qui respecte l'identité et qui obéit au tiers exclu vaut de tous au même degré.
Peirce le dit des individus d'un continu : « there cannot be a distinctive quality for each
individual » (RLT 248). -/
theorem aucune_qualite_distinctive (I : Identite H A) (hI : Inseparable I) (P : A → H)
    (hP : Respecte I P) (htiers : ∀ x, P x ⊔ (P x)ᶜ = ⊤) (x y : A) : P x = P y :=
  hI P _ hP (compl_respecte I hP) htiers (fun _ => inf_compl_self _) x y

/-- Si le tiers exclu vaut pour l'identité, une collection inséparable n'a qu'un individu. -/
theorem inseparable_avec_tiers_exclu (I : Identite H A) (hI : Inseparable I)
    (htiers : ∀ x y, I.eg x y ⊔ (I.eg x y)ᶜ = ⊤) (a b : A) : I.eg a b = ⊤ := by
  have h : I.eg a b = I.eg a a :=
    aucune_qualite_distinctive I hI (fun x => I.eg a x) (fun x y => I.trans a x y)
      (htiers a) b a
  rw [h, I.refl]

/-- En particulier, dans une logique classique, si nombreux que soient les degrés de vérité, une
collection inséparable n'a qu'un individu. -/
theorem inseparable_classique {B : Type*} [BooleanAlgebra B] (I : Identite B A)
    (hI : Inseparable I) (a b : A) : I.eg a b = ⊤ :=
  inseparable_avec_tiers_exclu I hI (fun _ _ => sup_compl_eq_top) a b

/-- Une collection indivisible n'est pas faite d'individus distincts : s'il y a au moins deux
individus, il y en a deux qui ne sont pas distincts l'un de l'autre. -/
theorem cohesion_force_fusion [Nontrivial H] (I : Identite H A) (hI : Indivisible I) {a b : A}
    (hab : a ≠ b) : ∃ x y, x ≠ y ∧ I.eg x y ≠ ⊥ := by
  classical
  by_contra hno
  have hno' : ∀ x y, x ≠ y → I.eg x y = ⊥ := by
    intro x y hxy
    by_contra h
    exact hno ⟨x, y, hxy, h⟩
  have hresp : ∀ P : A → H, Respecte I P := by
    intro P x y
    by_cases hxy : x = y
    · subst hxy
      exact inf_le_left
    · rw [hno' x y hxy, inf_bot_eq]
      exact bot_le
  rcases hI (fun x => if x = a then ⊤ else ⊥) (fun x => if x = a then ⊥ else ⊤)
    (hresp _) (hresp _) (fun x => by by_cases h : x = a <;> simp [h])
    (fun x => by by_cases h : x = a <;> simp [h]) with h | h
  · have h1 : (if b = a then (⊤ : H) else ⊥) = ⊤ := h b
    rw [ite_eq_right (Ne.symm hab)] at h1
    exact bot_ne_top h1
  · have h1 : (if a = a then (⊥ : H) else ⊤) = ⊤ := h a
    rw [ite_eq_left rfl] at h1
    exact bot_ne_top h1

/-- Dans une collection indivisible qui a au moins deux individus non identiques, le tiers
exclu ne vaut pas pour l'identité : il y a deux individus dont on ne peut pas dire « ou bien
identiques, ou bien distincts ». -/
theorem cohesion_sans_tiers_exclu [Nontrivial H] (I : Identite H A) (hI : Indivisible I)
    {a b : A} (hab : I.eg a b ≠ ⊤) : ∃ x y, I.eg x y ⊔ (I.eg x y)ᶜ ≠ ⊤ := by
  by_contra hno
  have hno' : ∀ x y, I.eg x y ⊔ (I.eg x y)ᶜ = ⊤ := by
    intro x y
    by_contra h
    exact hno ⟨x, y, h⟩
  have h1 : Respecte I (fun x => I.eg a x) := fun x y => I.trans a x y
  have h2 : Respecte I (fun x => (I.eg a x)ᶜ) := by
    intro x y
    show (I.eg a x)ᶜ ⊓ I.eg x y ≤ (I.eg a y)ᶜ
    rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
    have h3 : (I.eg a x)ᶜ ⊓ I.eg x y ⊓ I.eg a y ≤ I.eg a x := by
      refine le_trans (le_inf inf_le_right ?_) (I.trans a y x)
      rw [I.symm y x]
      exact inf_le_left.trans inf_le_right
    have h4 : (I.eg a x)ᶜ ⊓ I.eg x y ⊓ I.eg a y ≤ (I.eg a x)ᶜ := inf_le_left.trans inf_le_left
    exact (le_inf h3 h4).trans (inf_compl_self _).le
  rcases hI _ _ h1 h2 (fun x => hno' a x) (fun x => inf_compl_self _) with h | h
  · exact hab (h b)
  · have h5 : (I.eg a a)ᶜ = ⊤ := h a
    rw [I.refl, compl_top] at h5
    exact bot_ne_top h5

/-- Deux conditions suffisent pour qu'une collection soit indivisible : que les degrés de
vérité soient d'un seul tenant, et que deux individus quelconques soient reliés par un
troisième, qui se confond en partie avec chacun d'eux. -/
theorem indivisible_si_relies (I : Identite H A)
    (hH : ∀ u v : H, u ⊔ v = ⊤ → u ⊓ v = ⊥ → u = ⊤ ∨ v = ⊤)
    (hI : ∀ x y, ∃ z, I.eg x z ≠ ⊥ ∧ I.eg z y ≠ ⊥) : Indivisible I := by
  intro P Q hP hQ htop hbot
  have dich : ∀ x, P x = ⊤ ∨ Q x = ⊤ := fun x => hH _ _ (htop x) (hbot x)
  by_contra hno
  rw [not_or] at hno
  push Not at hno
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hno
  have hQx : Q x = ⊤ := (dich x).resolve_left hx
  have hPy : P y = ⊤ := (dich y).resolve_right hy
  obtain ⟨z, hz1, hz2⟩ := hI x y
  have h1 : I.eg x z ≤ Q z := by
    have h := hQ x z
    rwa [hQx, top_inf_eq] at h
  have h2 : I.eg z y ≤ P z := by
    have h := hP y z
    rwa [hPy, top_inf_eq, I.symm y z] at h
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

/-- La première de ces deux conditions est nécessaire : si la collection est indivisible, les
degrés de vérité sont d'un seul tenant. -/
theorem indivisible_connexe [Nonempty A] (I : Identite H A) (hI : Indivisible I) (u v : H)
    (h1 : u ⊔ v = ⊤) (h2 : u ⊓ v = ⊥) : u = ⊤ ∨ v = ⊤ := by
  obtain ⟨x⟩ := ‹Nonempty A›
  rcases hI (fun _ => u) (fun _ => v) (fun _ _ => inf_le_left) (fun _ _ => inf_le_left)
    (fun _ => h1) (fun _ => h2) with h | h
  · exact Or.inl (h x)
  · exact Or.inr (h x)

/-- Les deux notions diffèrent par cette seule condition : une collection est indivisible si et
seulement si elle est inséparable et que les degrés de vérité sont d'un seul tenant. -/
theorem indivisible_ssi [Nonempty A] (I : Identite H A) :
    Indivisible I ↔
      (∀ u v : H, u ⊔ v = ⊤ → u ⊓ v = ⊥ → u = ⊤ ∨ v = ⊤) ∧ Inseparable I := by
  constructor
  · exact fun hI => ⟨indivisible_connexe I hI, indivisible_inseparable I hI⟩
  · rintro ⟨hH, hI⟩ P Q hP hQ h1 h2
    obtain ⟨a⟩ := ‹Nonempty A›
    have hP' : ∀ x, P x = P a := fun x => hI P Q hP hQ h1 h2 x a
    have hQ' : ∀ x, Q x = Q a := fun x =>
      hI Q P hQ hP (fun z => (sup_comm _ _).trans (h1 z)) (fun z => (inf_comm _ _).trans (h2 z)) x a
    rcases hH (P a) (Q a) (h1 a) (h2 a) with h | h
    · exact Or.inl fun x => (hP' x).trans h
    · exact Or.inr fun x => (hQ' x).trans h

/-- Une ligne se sépare à un point b dès que, pour tout x avant b et tout y, la question « y
est-il après x, ou avant b ? » reçoit toujours l'une des deux réponses. On suppose l'ordre
comparable (si x est avant b, tout y est après x ou avant b) et on demande qu'un point au
moins soit pleinement avant b. -/
theorem reponses_separent [Nontrivial H] (I : Identite H A) (avant : A → A → H)
    (hirr : ∀ a, avant a a = ⊥) (hcomp : ∀ a b c, avant a b ≤ avant a c ⊔ avant c b)
    (hexcl : ∀ a b, I.eg a b ⊓ avant a b = ⊥) {a b : A} (hab : avant a b = ⊤)
    (hou : ∀ x y, avant x b = ⊤ → avant x y ⊔ avant y b = ⊤ →
      avant x y = ⊤ ∨ avant y b = ⊤) : ¬ Inseparable I := by
  classical
  intro hI
  have key : ∀ x y, avant x b = ⊤ → avant y b ≠ ⊤ → I.eg x y = ⊥ := by
    intro x y hx hy
    have h1 := hcomp x b y
    rw [hx, top_le_iff] at h1
    rcases hou x y hx h1 with h2 | h2
    · have h3 := hexcl x y
      rwa [h2, inf_top_eq] at h3
    · exact absurd h2 hy
  have hP : Respecte I (fun x => if avant x b = ⊤ then ⊤ else ⊥) := by
    intro x y
    show (if avant x b = ⊤ then (⊤ : H) else ⊥) ⊓ I.eg x y ≤ if avant y b = ⊤ then ⊤ else ⊥
    by_cases hx : avant x b = ⊤
    · by_cases hy : avant y b = ⊤
      · rw [ite_eq_left hy]
        exact le_top
      · rw [key x y hx hy, inf_bot_eq]
        exact bot_le
    · rw [ite_eq_right hx, bot_inf_eq]
      exact bot_le
  have hQ : Respecte I (fun x => if avant x b = ⊤ then ⊥ else ⊤) := by
    intro x y
    show (if avant x b = ⊤ then (⊥ : H) else ⊤) ⊓ I.eg x y ≤ if avant y b = ⊤ then ⊥ else ⊤
    by_cases hx : avant x b = ⊤
    · rw [ite_eq_left hx, bot_inf_eq]
      exact bot_le
    · by_cases hy : avant y b = ⊤
      · rw [I.symm x y, key y x hy hx, inf_bot_eq]
        exact bot_le
      · rw [ite_eq_right hy]
        exact le_top
  have h : (if avant a b = ⊤ then (⊤ : H) else ⊥) = if avant b b = ⊤ then ⊤ else ⊥ :=
    hI _ _ hP hQ (fun x => by by_cases h : avant x b = ⊤ <;> simp [h])
      (fun x => by by_cases h : avant x b = ⊤ <;> simp [h]) a b
  rw [ite_eq_left hab, ite_eq_right (by rw [hirr b]; exact bot_ne_top)] at h
  exact top_ne_bot h

theorem reponses_divisent [Nontrivial H] (I : Identite H A) (avant : A → A → H)
    (hirr : ∀ a, avant a a = ⊥) (hcomp : ∀ a b c, avant a b ≤ avant a c ⊔ avant c b)
    (hexcl : ∀ a b, I.eg a b ⊓ avant a b = ⊥) {a b : A} (hab : avant a b = ⊤)
    (hou : ∀ x y, avant x b = ⊤ → avant x y ⊔ avant y b = ⊤ →
      avant x y = ⊤ ∨ avant y b = ⊤) : ¬ Indivisible I :=
  fun hI => reponses_separent I avant hirr hcomp hexcl hab hou (indivisible_inseparable I hI)

/-- En particulier, la ligne se divise si « p ou q » n'est jamais vrai sans que p soit vrai ou
que q soit vrai. -/
theorem disjonction_divise [Nontrivial H] (I : Identite H A) (avant : A → A → H)
    (hirr : ∀ a, avant a a = ⊥) (hcomp : ∀ a b c, avant a b ≤ avant a c ⊔ avant c b)
    (hexcl : ∀ a b, I.eg a b ⊓ avant a b = ⊥)
    (hou : ∀ u v : H, u ⊔ v = ⊤ → u = ⊤ ∨ v = ⊤) {a b : A} (hab : avant a b = ⊤) :
    ¬ Indivisible I :=
  reponses_divisent I avant hirr hcomp hexcl hab fun _ _ _ h => hou _ _ h

/-- Le point général. Sur une ligne qu'on ne peut pas couper et qui a deux points séparés, il y
a un point y placé comme le triangle en général de Peirce, qui n'est ni isocèle ni scalène
(CP 5.505). « y est après x ou avant b » est vrai de lui, sans que « y est après x » le soit,
ni « y est avant b » ; et les deux membres empiètent l'un sur l'autre. -/
theorem point_general [Nontrivial H] (I : Identite H A) (hI : Indivisible I) (avant : A → A → H)
    (hirr : ∀ a, avant a a = ⊥) (hcomp : ∀ a b c, avant a b ≤ avant a c ⊔ avant c b)
    (hexcl : ∀ a b, I.eg a b ⊓ avant a b = ⊥) {a b : A} (hab : avant a b = ⊤) :
    ∃ x y, avant x b = ⊤ ∧ avant x y ⊔ avant y b = ⊤ ∧ avant x y ≠ ⊤ ∧ avant y b ≠ ⊤ ∧
      avant x y ⊓ avant y b ≠ ⊥ := by
  by_contra hno
  refine reponses_divisent I avant hirr hcomp hexcl hab (fun x y hx hxy => ?_) hI
  by_contra h
  rw [not_or] at h
  refine hno ⟨x, y, hx, hxy, h.1, h.2, fun h0 => ?_⟩
  have : Nonempty A := ⟨a⟩
  rcases indivisible_connexe I hI _ _ hxy h0 with h1 | h1
  · exact h.1 h1
  · exact h.2 h1

/-- C'est le cas chaque fois qu'il y a une occasion première, telle que ce qui vaut à cette
occasion vaut partout : par exemple l'état présent des connaissances, quand les occasions
sont les états à venir. -/
theorem occasion_premiere {T : Type*} [TopologicalSpace T] (r : T)
    (hr : ∀ U : TopologicalSpace.Opens T, r ∈ U → U = ⊤) (u v : TopologicalSpace.Opens T)
    (h : u ⊔ v = ⊤) : u = ⊤ ∨ v = ⊤ := by
  have h1 : r ∈ u ⊔ v := by
    rw [h]
    exact TopologicalSpace.Opens.mem_top r
  rcases TopologicalSpace.Opens.mem_sup.mp h1 with h2 | h2
  · exact Or.inl (hr u h2)
  · exact Or.inr (hr v h2)

end Cohesion
