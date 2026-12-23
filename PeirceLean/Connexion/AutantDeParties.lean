import PeirceLean.Connexion.PlacePotentielle
import PeirceLean.Connexion.Repartitions

/-!
  Une ligne qui a autant de points que de sous-collections possibles, et qu'on ne peut pas
  couper. Enquête E013.

  Le manuscrit 28 définit la collection « supermultitudineuse » par cette égalité (NEM 3:86).
  La construction qu'il en donne, réunir toutes les multitudes, échoue
  (`Agregat.agregat_du_manuscrit_28`). La définition, elle, se réalise ici sur une ligne
  cohésive.

  Un point de cette ligne est une grandeur qui varie continûment selon l'occasion et
  qu'une expression décrit autour de chaque occasion. Il n'y a qu'une multitude dénombrable
  d'expressions, mais on peut en changer d'une occasion à l'autre.
-/

open Filter TopologicalSpace Topology

namespace AutantDeParties

open Fusion PlaceEtCohesion

noncomputable section

/-! ### Les expressions -/

/-- Les expressions formées avec l'occasion et les nombres rationnels. -/
inductive Terme : Type
  | occasion : Terme
  | nombre (q : ℚ) : Terme
  | somme (a b : Terme) : Terme
  | oppose (a : Terme) : Terme
  | produit (a b : Terme) : Terme
  | plusGrand (a b : Terme) : Terme
  | plusPetit (a b : Terme) : Terme
  | quotient (n : ℕ) (a b : Terme) : Terme
  deriving Countable

/-- La grandeur que décrit une expression. Le quotient de a par b est pris avec un
dénominateur au moins égal à 1/(n+1), pour rester défini partout. -/
def valeur : Terme → C(ℝ, ℝ)
  | .occasion => ⟨fun t => t, continuous_id⟩
  | .nombre q => ⟨fun _ => (q : ℝ), continuous_const⟩
  | .somme a b =>
      ⟨fun t => valeur a t + valeur b t, (valeur a).continuous.add (valeur b).continuous⟩
  | .oppose a => ⟨fun t => -valeur a t, (valeur a).continuous.neg⟩
  | .produit a b =>
      ⟨fun t => valeur a t * valeur b t, (valeur a).continuous.mul (valeur b).continuous⟩
  | .plusGrand a b =>
      ⟨fun t => max (valeur a t) (valeur b t), (valeur a).continuous.max (valeur b).continuous⟩
  | .plusPetit a b =>
      ⟨fun t => min (valeur a t) (valeur b t), (valeur a).continuous.min (valeur b).continuous⟩
  | .quotient n a b =>
      ⟨fun t => valeur a t / max (valeur b t) (1 / ((n : ℝ) + 1)),
        (valeur a).continuous.div ((valeur b).continuous.max continuous_const) fun _ =>
          ne_of_gt (lt_max_of_lt_right (by positivity))⟩

/-! ### Les grandeurs descriptibles -/

/-- Une grandeur est descriptible si, autour de chaque occasion, une expression la décrit. -/
def Descriptible (f : C(ℝ, ℝ)) : Prop := ∀ t, ∃ k, ∀ᶠ s in 𝓝 t, f s = valeur k s

theorem descriptible_valeur (k : Terme) : Descriptible (valeur k) :=
  fun _ => ⟨k, Eventually.of_forall fun _ => rfl⟩

theorem descriptible_deux {f g h : C(ℝ, ℝ)} (hf : Descriptible f) (hg : Descriptible g)
    (op : Terme → Terme → Terme) (φ : ℝ → ℝ → ℝ)
    (hop : ∀ a b s, valeur (op a b) s = φ (valeur a s) (valeur b s))
    (hh : ∀ s, h s = φ (f s) (g s)) : Descriptible h := by
  intro t
  obtain ⟨a, ha⟩ := hf t
  obtain ⟨b, hb⟩ := hg t
  refine ⟨op a b, ?_⟩
  filter_upwards [ha, hb] with s h1 h2
  rw [hh, hop, h1, h2]

theorem descriptible_quotient {f g h : C(ℝ, ℝ)} (hf : Descriptible f) (hg : Descriptible g)
    (hpos : ∀ s, 0 < g s) (hh : ∀ s, h s = f s / g s) : Descriptible h := by
  intro t
  obtain ⟨a, ha⟩ := hf t
  obtain ⟨b, hb⟩ := hg t
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos t)
  have h3 : ∀ᶠ s in 𝓝 t, 1 / ((n : ℝ) + 1) < g s :=
    (isOpen_lt continuous_const g.continuous).mem_nhds hn
  refine ⟨.quotient n a b, ?_⟩
  filter_upwards [ha, hb, h3] with s h1 h2 h4
  show h s = valeur a s / max (valeur b s) (1 / ((n : ℝ) + 1))
  rw [hh, ← h1, ← h2, max_eq_left h4.le]

/-- Les grandeurs descriptibles forment un groupe : on les ajoute, on en prend l'opposée. -/
def Grandeurs : AddSubgroup C(ℝ, ℝ) where
  carrier := {f | Descriptible f}
  add_mem' {f g} hf hg := by
    have hf' : Descriptible f := hf
    have hg' : Descriptible g := hg
    show Descriptible (f + g)
    exact descriptible_deux hf' hg' .somme (fun x y => x + y) (fun _ _ _ => rfl) fun _ => rfl
  zero_mem' := by
    show Descriptible 0
    refine fun t => ⟨.nombre 0, Eventually.of_forall fun s => ?_⟩
    show (0 : ℝ) = ((0 : ℚ) : ℝ)
    rw [Rat.cast_zero]
  neg_mem' {f} hf := by
    have hf' : Descriptible f := hf
    show Descriptible (-f)
    exact descriptible_deux hf' hf' (fun a _ => .oppose a) (fun x _ => -x)
      (fun _ _ _ => rfl) fun _ => rfl

theorem descriptible_de (f : Grandeurs) : Descriptible f.1 := f.2

def grandeur (f : C(ℝ, ℝ)) (h : Descriptible f) : Grandeurs := ⟨f, h⟩

/-- La grandeur qui garde la même valeur à toutes les occasions. -/
def constante (q : ℚ) : Grandeurs := grandeur (valeur (.nombre q)) (descriptible_valeur _)

def temps : Grandeurs := grandeur (valeur .occasion) (descriptible_valeur _)

def produit (f g : Grandeurs) : Grandeurs :=
  grandeur ⟨fun t => f.1 t * g.1 t, f.1.continuous.mul g.1.continuous⟩
    (descriptible_deux (descriptible_de f) (descriptible_de g) .produit (fun x y => x * y)
      (fun _ _ _ => rfl) fun _ => rfl)

def plusGrand (f g : Grandeurs) : Grandeurs :=
  grandeur ⟨fun t => max (f.1 t) (g.1 t), f.1.continuous.max g.1.continuous⟩
    (descriptible_deux (descriptible_de f) (descriptible_de g) .plusGrand (fun x y => max x y)
      (fun _ _ _ => rfl) fun _ => rfl)

def plusPetit (f g : Grandeurs) : Grandeurs :=
  grandeur ⟨fun t => min (f.1 t) (g.1 t), f.1.continuous.min g.1.continuous⟩
    (descriptible_deux (descriptible_de f) (descriptible_de g) .plusPetit (fun x y => min x y)
      (fun _ _ _ => rfl) fun _ => rfl)

def quotient (f g : Grandeurs) (hg : ∀ t, 0 < g.1 t) : Grandeurs :=
  grandeur ⟨fun t => f.1 t / g.1 t, f.1.continuous.div g.1.continuous fun t => ne_of_gt (hg t)⟩
    (descriptible_quotient (descriptible_de f) (descriptible_de g) hg fun _ => rfl)

/-! ### Les grandeurs descriptibles forment une ligne cohésive -/

/-- Deux grandeurs descriptibles sont reliées par une troisième. -/
theorem relier (x y : Grandeurs) : ∃ z : Grandeurs, ident x.1 z.1 ≠ ⊥ ∧ ident z.1 y.1 ≠ ⊥ := by
  obtain ⟨z, hz, h1, h2⟩ := recoller_explicite x.1 y.1
  let r : Grandeurs := plusGrand (constante 0) (plusPetit (constante 1) temps)
  have h4 : z = (produit (constante 1 + -r) x + produit r y).1 := by
    ext t
    rw [hz]
    show (1 - max 0 (min 1 t)) * x.1 t + max 0 (min 1 t) * y.1 t =
      (((1 : ℚ) : ℝ) + -(max ((0 : ℚ) : ℝ) (min ((1 : ℚ) : ℝ) t))) * x.1 t +
        max ((0 : ℚ) : ℝ) (min ((1 : ℚ) : ℝ) t) * y.1 t
    rw [Rat.cast_zero, Rat.cast_one]
    ring
  have h3 : Descriptible z := by
    rw [h4]
    exact descriptible_de _
  exact ⟨grandeur z h3, h1, h2⟩

/-- Un groupe fini non vide de grandeurs a un plus grand, qui reste en deçà de tout ce qui est
au-delà du groupe. -/
theorem majorant (s : Finset Grandeurs) :
    s = ∅ ∨ ∃ m : Grandeurs, (∀ a ∈ s, ∀ u, a.1 u ≤ m.1 u) ∧
      ∀ b : C(ℝ, ℝ), (∀ a ∈ s, ∀ u, a.1 u < b u) → ∀ u, m.1 u < b u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl rfl
  | insert a s ha ih =>
    right
    rcases ih with ih | ⟨m, h1, h2⟩
    · subst ih
      refine ⟨a, fun x hx u => ?_, fun b hb u => hb a (Finset.mem_insert_self a ∅) u⟩
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact le_of_eq (by rw [hx])
      · exact absurd hx (Finset.notMem_empty x)
    · refine ⟨plusGrand a m, fun x hx u => ?_, fun b hb u => ?_⟩
      · show x.1 u ≤ max (a.1 u) (m.1 u)
        rcases Finset.mem_insert.mp hx with hx | hx
        · rw [hx]
          exact le_max_left _ _
        · exact (h1 x hx u).trans (le_max_right _ _)
      · show max (a.1 u) (m.1 u) < b u
        exact max_lt (hb a (Finset.mem_insert_self a s) u)
          (h2 b (fun x hx => hb x (Finset.mem_insert_of_mem hx)) u)

theorem minorant (t : Finset Grandeurs) :
    t = ∅ ∨ ∃ m : Grandeurs, (∀ b ∈ t, ∀ u, m.1 u ≤ b.1 u) ∧
      ∀ a : C(ℝ, ℝ), (∀ b ∈ t, ∀ u, a u < b.1 u) → ∀ u, a u < m.1 u := by
  classical
  rcases majorant (t.image fun b => -b) with h | ⟨m, h1, h2⟩
  · exact Or.inl (Finset.image_eq_empty.mp h)
  · refine Or.inr ⟨-m, fun b hb u => ?_, fun a ha u => ?_⟩
    · have h3 : -(b.1 u) ≤ m.1 u := h1 (-b) (Finset.mem_image_of_mem _ hb) u
      show -(m.1 u) ≤ b.1 u
      linarith
    · have h3 : m.1 u < -(a u) := h2 (-a) (fun x hx v => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        have h4 := ha b hb v
        show -(b.1 v) < -(a v)
        linarith) u
      show a u < -(m.1 u)
      linarith

/-- Entre deux groupes finis de grandeurs descriptibles, il y en a une. -/
theorem place (s t : Finset Grandeurs) (h : ∀ a ∈ s, ∀ b ∈ t, ∀ u, a.1 u < b.1 u) :
    ∃ x : Grandeurs, (∀ a ∈ s, ∀ u, a.1 u < x.1 u) ∧ ∀ b ∈ t, ∀ u, x.1 u < b.1 u := by
  rcases majorant s with hs | ⟨m, hm1, hm2⟩
  · rcases minorant t with ht | ⟨n, hn1, hn2⟩
    · subst hs
      subst ht
      exact ⟨0, fun a ha => absurd ha (Finset.notMem_empty a),
        fun b hb => absurd hb (Finset.notMem_empty b)⟩
    · subst hs
      refine ⟨n + -constante 1, fun a ha => absurd ha (Finset.notMem_empty a),
        fun b hb u => ?_⟩
      have h1 := hn1 b hb u
      show n.1 u + -((1 : ℚ) : ℝ) < b.1 u
      rw [Rat.cast_one]
      linarith
  · rcases minorant t with ht | ⟨n, hn1, hn2⟩
    · subst ht
      refine ⟨m + constante 1, fun a ha u => ?_, fun b hb => absurd hb (Finset.notMem_empty b)⟩
      have h1 := hm1 a ha u
      show a.1 u < m.1 u + ((1 : ℚ) : ℝ)
      rw [Rat.cast_one]
      linarith
    · have hmn : ∀ u, m.1 u < n.1 u := hn2 m.1 fun b hb => hm2 b.1 fun a ha => h a ha b hb
      have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
      have hpos : ∀ u, 0 < (constante 2).1 u := by
        intro u
        show (0 : ℝ) < ((2 : ℚ) : ℝ)
        rw [h2]
        norm_num
      refine ⟨quotient (m + n) (constante 2) hpos, fun a ha u => ?_, fun b hb u => ?_⟩
      · have h1 := hm1 a ha u
        have h3 := hmn u
        show a.1 u < (m.1 u + n.1 u) / ((2 : ℚ) : ℝ)
        rw [h2]
        linarith
      · have h1 := hn1 b hb u
        have h3 := hmn u
        show (m.1 u + n.1 u) / ((2 : ℚ) : ℝ) < b.1 u
        rw [h2]
        linarith

/-- On retrouve une valeur à partir de sa valeur aplatie. -/
theorem aplatir_retour (y : ℝ) :
    PlacePotentielle.aplatir y / (1 - |PlacePotentielle.aplatir y|) = y := by
  have hy : 0 < 1 + |y| := by positivity
  have h1 : |PlacePotentielle.aplatir y| = |y| / (1 + |y|) := by
    show |y / (1 + |y|)| = |y| / (1 + |y|)
    rw [abs_div, abs_of_pos hy]
  have h2 : 1 - |y| / (1 + |y|) = 1 / (1 + |y|) := by
    rw [eq_div_iff hy.ne', sub_mul, div_mul_cancel₀ _ hy.ne']
    ring
  rw [h1, h2]
  show y / (1 + |y|) / (1 / (1 + |y|)) = y
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ hy.ne', div_one]

/-- Le segment entre deux grandeurs descriptibles séparées est semblable à la ligne des
grandeurs descriptibles. -/
theorem semblable (a b : Grandeurs) (hab : ∀ t, a.1 t < b.1 t) :
    ∃ g : Grandeurs → Grandeurs, (∀ x y t, (g x).1 t < (g y).1 t ↔ x.1 t < y.1 t) ∧
      ∀ z, (∃ x, g x = z) ↔ (∀ t, a.1 t < z.1 t) ∧ ∀ t, z.1 t < b.1 t := by
  obtain ⟨g₀, hf, h1, h2⟩ := PlacePotentielle.segment_semblable a.1 b.1 hab
  have habs : ∀ y : ℝ, max y (-y) = |y| := fun y => abs_eq_max_neg.symm
  have hg : ∀ x : Grandeurs, Descriptible (g₀ x.1) := by
    intro x
    have hx : ∀ t, 0 < (constante 1 + plusGrand x (-x)).1 t := by
      intro t
      show 0 < ((1 : ℚ) : ℝ) + max (x.1 t) (-(x.1 t))
      rw [habs, Rat.cast_one]
      positivity
    have h5 : g₀ x.1 = (produit (constante (1 / 2)) (a + b) +
        produit (produit (constante (1 / 2)) (b + -a)) (quotient x _ hx)).1 := by
      ext t
      rw [hf]
      show (a.1 t + b.1 t) / 2 + (b.1 t - a.1 t) / 2 * (x.1 t / (1 + |x.1 t|)) =
        ((1 / 2 : ℚ) : ℝ) * (a.1 t + b.1 t) + ((1 / 2 : ℚ) : ℝ) * (b.1 t + -(a.1 t)) *
          (x.1 t / (((1 : ℚ) : ℝ) + max (x.1 t) (-(x.1 t))))
      have h6 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      rw [habs, Rat.cast_one, h6]
      ring
    rw [h5]
    exact descriptible_de _
  have hinv : ∀ (z : Grandeurs) (x₀ : C(ℝ, ℝ)), g₀ x₀ = z.1 → Descriptible x₀ := by
    intro z x₀ hz
    have hba : ∀ t, 0 < (b + -a).1 t := by
      intro t
      show 0 < b.1 t + -(a.1 t)
      linarith [hab t]
    obtain ⟨s, hs⟩ : ∃ s : Grandeurs, ∀ t, s.1 t = PlacePotentielle.aplatir (x₀ t) := by
      refine ⟨quotient (z + z + -a + -b) (b + -a) hba, fun t => ?_⟩
      have h3 : (a.1 t + b.1 t) / 2 + (b.1 t - a.1 t) / 2 * PlacePotentielle.aplatir (x₀ t) =
          z.1 t := by rw [← hf, hz]
      have h4 : b.1 t + -(a.1 t) ≠ 0 := ne_of_gt (hba t)
      show (z.1 t + z.1 t + -(a.1 t) + -(b.1 t)) / (b.1 t + -(a.1 t)) =
        PlacePotentielle.aplatir (x₀ t)
      rw [div_eq_iff h4, ← h3]
      ring
    have hs1 : ∀ t, 0 < (constante 1 + -plusGrand s (-s)).1 t := by
      intro t
      have h6 : |s.1 t| < 1 := by
        rw [hs t]
        exact abs_lt.mpr (PlacePotentielle.aplatir_bornes _)
      show 0 < ((1 : ℚ) : ℝ) + -(max (s.1 t) (-(s.1 t)))
      rw [habs, Rat.cast_one]
      linarith
    have h7 : x₀ = (quotient s _ hs1).1 := by
      ext t
      show x₀ t = s.1 t / (((1 : ℚ) : ℝ) + -(max (s.1 t) (-(s.1 t))))
      rw [habs, Rat.cast_one, hs t, ← sub_eq_add_neg, aplatir_retour]
    rw [h7]
    exact descriptible_de _
  refine ⟨fun x => grandeur (g₀ x.1) (hg x), fun x y t => h1 x.1 y.1 t, fun z => ?_⟩
  rw [← h2 z.1]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, congrArg Subtype.val hx⟩
  · rintro ⟨x₀, hx₀⟩
    exact ⟨grandeur x₀ (hinv z x₀ hx₀), Subtype.ext hx₀⟩

/-- La ligne des grandeurs descriptibles. -/
def ligne : PlacePotentielle.LigneCohesive (Opens ℝ) Grandeurs where
  distinguer := PlacePotentielle.etage.distinguer
  identite :=
    { eg := fun f g => ident f.1 g.1
      refl := fun f => ident_refl f.1
      symm := fun f g => ident_symm f.1 g.1
      trans := fun f g h => ident_trans f.1 g.1 h.1 }
  avant f g := PlaceEtCohesion.avant f.1 g.1
  irrefl f := avant_irrefl f.1
  trans f g h := avant_trans f.1 g.1 h.1
  compare f g h := avant_compare f.1 g.1 h.1
  serre f g := avant_serre f.1 g.1
  glisser f g h := PlacePotentielle.etage.glisser f.1 g.1 h.1
  connexe _ _ := occasions_connexes
  relier := relier
  place s t h := by
    obtain ⟨x, h1, h2⟩ := place s t fun a ha b hb => (avant_top a.1 b.1).mp (h a ha b hb)
    exact ⟨x, fun a ha => (avant_top a.1 x.1).mpr (h1 a ha),
      fun b hb => (avant_top x.1 b.1).mpr (h2 b hb)⟩
  separe f g h := Subtype.ext (PlacePotentielle.etage.separe f.1 g.1 h)
  semblable a b h := by
    obtain ⟨g, h1, h2⟩ := semblable a b ((avant_top a.1 b.1).mp h)
    refine ⟨g, fun x y => ?_, fun z => ?_⟩
    · apply Opens.ext
      show {t : ℝ | (g x).1 t < (g y).1 t} = {t : ℝ | x.1 t < y.1 t}
      ext t
      exact h1 x y t
    · show (∃ x, g x = z) ↔ PlaceEtCohesion.avant a.1 z.1 = ⊤ ∧
        PlaceEtCohesion.avant z.1 b.1 = ⊤
      rw [avant_top, avant_top]
      exact h2 z

/-- On ne peut pas la couper. -/
theorem ligne_indivisible : Cohesion.Indivisible ligne.identite :=
  PlacePotentielle.indivisible ligne

/-! ### Combien de sous-collections possibles ? -/

/-- Il n'y a pas plus de degrés de vérité que de nombres réels. -/
theorem degres_au_plus_continu : Cardinal.mk (Opens ℝ) ≤ Cardinal.continuum := by
  have hB : (countableBasis ℝ).Countable := countable_countableBasis ℝ
  have : Countable (countableBasis ℝ) := hB.to_subtype
  let F : Opens ℝ → Set (countableBasis ℝ) := fun U => {b | (b.1 : Set ℝ) ⊆ (U : Set ℝ)}
  have key : ∀ U V : Opens ℝ, F U = F V → (U : Set ℝ) ⊆ (V : Set ℝ) := by
    intro U V h x hx
    obtain ⟨b, hb, hxb, hbU⟩ :=
      (isBasis_countableBasis ℝ).exists_subset_of_mem_open hx U.isOpen
    have h1 : (⟨b, hb⟩ : countableBasis ℝ) ∈ F U := hbU
    rw [h] at h1
    have h2 : b ⊆ (V : Set ℝ) := h1
    exact h2 hxb
  have hF : Function.Injective F := fun U V h =>
    Opens.ext (Set.Subset.antisymm (key U V h) (key V U h.symm))
  calc Cardinal.mk (Opens ℝ) ≤ Cardinal.mk (Set (countableBasis ℝ)) :=
        Cardinal.mk_le_of_injective hF
    _ = 2 ^ Cardinal.mk (countableBasis ℝ) := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0 := Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

/-- Une sous-collection possible est déterminée par ce qu'elle dit des expressions. Il n'y a
donc pas plus de sous-collections possibles que de nombres réels. -/
theorem parties_au_plus_continu :
    Cardinal.mk (SousCollection ligne.identite) ≤ Cardinal.continuum := by
  let e : Terme → Grandeurs := fun k => grandeur (valeur k) (descriptible_valeur k)
  let Φ : SousCollection ligne.identite → Terme → Opens ℝ := fun P k => P.1 (e k)
  have key : ∀ P Q : SousCollection ligne.identite, Φ P = Φ Q → ∀ x, P.1 x ≤ Q.1 x := by
    intro P Q h x t ht
    obtain ⟨k, hk⟩ := descriptible_de x t
    have h1 : t ∈ ident x.1 (e k).1 := by
      show t ∈ interior {s : ℝ | x.1 s = valeur k s}
      rw [mem_interior_iff_mem_nhds]
      exact hk
    have h2 : t ∈ P.1 (e k) := P.2 x (e k) (Opens.mem_inf.mpr ⟨ht, h1⟩)
    have h3 : P.1 (e k) = Q.1 (e k) := congrFun h k
    rw [h3] at h2
    have h4 : t ∈ ident (e k).1 x.1 := by
      rw [ident_symm]
      exact h1
    exact Q.2 (e k) x (Opens.mem_inf.mpr ⟨h2, h4⟩)
  have hΦ : Function.Injective Φ := fun P Q h =>
    Subtype.ext (funext fun x => le_antisymm (key P Q h x) (key Q P h.symm x))
  calc Cardinal.mk (SousCollection ligne.identite) ≤ Cardinal.mk (Terme → Opens ℝ) :=
        Cardinal.mk_le_of_injective hΦ
    _ = Cardinal.mk (Opens ℝ) ^ Cardinal.mk Terme := (Cardinal.power_def _ _).symm
    _ ≤ Cardinal.continuum ^ Cardinal.mk Terme :=
        Cardinal.power_le_power_right degres_au_plus_continu
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

/-! ### Combien de points ? -/

/-- Une bosse placée entre n et n+1. -/
def bosse (n : ℕ) : Terme :=
  .plusGrand (.nombre 0) (.produit (.somme .occasion (.nombre (-(n : ℚ))))
    (.somme (.nombre ((n : ℚ) + 1)) (.oppose .occasion)))

theorem valeur_bosse (n : ℕ) (t : ℝ) :
    valeur (bosse n) t = max 0 ((t - n) * (n + 1 - t)) := by
  have h0 : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
  have h1 : ((-(n : ℚ) : ℚ) : ℝ) = -(n : ℝ) := by simp
  have h2 : (((n : ℚ) + 1 : ℚ) : ℝ) = (n : ℝ) + 1 := by simp
  show max ((0 : ℚ) : ℝ) ((t + ((-(n : ℚ) : ℚ) : ℝ)) * ((((n : ℚ) + 1 : ℚ) : ℝ) + -t)) = _
  rw [h0, h1, h2, ← sub_eq_add_neg, ← sub_eq_add_neg]

open Classical in
/-- La bosse de rang n si n est dans u, rien sinon. -/
def marque (u : Set ℕ) (n : ℕ) : Terme := if n ∈ u then bosse n else .nombre 0

theorem marque_oui {u : Set ℕ} {n : ℕ} (h : n ∈ u) (t : ℝ) :
    valeur (marque u n) t = max 0 ((t - n) * (n + 1 - t)) := by
  have h1 : marque u n = bosse n := ite_eq_left h
  rw [h1, valeur_bosse]

theorem marque_non {u : Set ℕ} {n : ℕ} (h : n ∉ u) (t : ℝ) : valeur (marque u n) t = 0 := by
  have h1 : marque u n = .nombre 0 := ite_eq_right h
  rw [h1]
  exact Rat.cast_zero

theorem marque_dehors (u : Set ℕ) (n : ℕ) (t : ℝ) (h : (t - n) * (n + 1 - t) ≤ 0) :
    valeur (marque u n) t = 0 := by
  by_cases hn : n ∈ u
  · rw [marque_oui hn, max_eq_left h]
  · exact marque_non hn t

/-- Les bosses de rang plus petit que N. -/
def debut (u : Set ℕ) : ℕ → Terme
  | 0 => .nombre 0
  | n + 1 => .somme (debut u n) (marque u n)

theorem debut_suivant (u : Set ℕ) (n : ℕ) (t : ℝ) :
    valeur (debut u (n + 1)) t = valeur (debut u n) t + valeur (marque u n) t := rfl

theorem debut_stable (u : Set ℕ) {N M : ℕ} (h : N ≤ M) {t : ℝ} (ht : t ≤ N) :
    valeur (debut u M) t = valeur (debut u N) t := by
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have h1 : (N : ℝ) ≤ M := Nat.cast_le.mpr hM
    rw [debut_suivant, ih, marque_dehors, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem debut_nul (u : Set ℕ) (N : ℕ) {t : ℝ} (ht : (N : ℝ) ≤ t) : valeur (debut u N) t = 0 := by
  induction N with
  | zero => exact Rat.cast_zero
  | succ N ih =>
    have h1 : (N : ℝ) + 1 ≤ t := by
      have h2 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [← h2]
      exact ht
    rw [debut_suivant, ih (by linarith), marque_dehors, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem empreinte_locale (u : Set ℕ) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, valeur (debut u ⌈s⌉₊) s = valeur (debut u (⌈t⌉₊ + 1)) s := by
  have h1 : t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil t) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  filter_upwards [isOpen_Iio.mem_nhds h1] with s hs
  have hs' : s < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := hs
  exact (debut_stable u (Nat.ceil_le.mpr hs'.le) (Nat.le_ceil s)).symm

/-- À chaque collection u de nombres entiers, un point de la ligne : une bosse entre n et n+1
pour chaque n de u. -/
def empreinte (u : Set ℕ) : Grandeurs :=
  grandeur ⟨fun t => valeur (debut u ⌈t⌉₊) t, continuous_iff_continuousAt.mpr fun t =>
      (valeur (debut u (⌈t⌉₊ + 1))).continuous.continuousAt.congr
        ((empreinte_locale u t).mono fun _ hs => hs.symm)⟩
    fun t => ⟨debut u (⌈t⌉₊ + 1), empreinte_locale u t⟩

theorem empreinte_en (u : Set ℕ) (n : ℕ) :
    (empreinte u).1 ((n : ℝ) + 1 / 2) = valeur (marque u n) ((n : ℝ) + 1 / 2) := by
  have h1 : ((n : ℝ) + 1 / 2) ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  show valeur (debut u ⌈(n : ℝ) + 1 / 2⌉₊) ((n : ℝ) + 1 / 2) = _
  rw [← debut_stable u (Nat.ceil_le.mpr h1) (Nat.le_ceil _), debut_suivant,
    debut_nul u n (by linarith), zero_add]

theorem empreinte_injective : Function.Injective empreinte := by
  have key : ∀ (u : Set ℕ) (n : ℕ), n ∈ u ↔ (empreinte u).1 ((n : ℝ) + 1 / 2) ≠ 0 := by
    intro u n
    rw [empreinte_en]
    constructor
    · intro h
      rw [marque_oui h]
      have h1 : (0 : ℝ) < ((n : ℝ) + 1 / 2 - n) * (n + 1 - ((n : ℝ) + 1 / 2)) := by
        have h2 : ((n : ℝ) + 1 / 2 - n) * (n + 1 - ((n : ℝ) + 1 / 2)) = 1 / 4 := by ring
        rw [h2]
        norm_num
      exact ne_of_gt (lt_max_of_lt_right h1)
    · intro h
      by_contra hn
      exact h (marque_non hn _)
  intro u v h
  ext n
  rw [key u n, key v n, h]

theorem points_au_moins_continu : Cardinal.continuum ≤ Cardinal.mk Grandeurs := by
  rw [← Cardinal.mk_set_nat]
  exact Cardinal.mk_le_of_injective empreinte_injective

/-! ### Le résultat -/

/-- La définition du manuscrit 28 (NEM 3:86, RLT 158-159) réalisée sur une ligne qu'on ne peut
pas couper : il y a autant de points que de sous-collections possibles de points. -/
theorem autant_de_points_que_de_parties :
    Nonempty (Grandeurs ≃ SousCollection ligne.identite) := by
  refine Cardinal.eq.mp (le_antisymm ?_
    (parties_au_plus_continu.trans points_au_moins_continu))
  refine Cardinal.mk_le_of_injective (f := fun x : Grandeurs =>
    (⟨fun y => ligne.identite.eg x y, fun y z => ligne.identite.trans x y z⟩ :
      SousCollection ligne.identite)) ?_
  intro x y h
  have h1 : ligne.identite.eg x x = ligne.identite.eg y x :=
    congrFun (congrArg Subtype.val h) x
  rw [ligne.identite.refl] at h1
  exact (ligne.separe y x h1.symm).symm

/-- Les points marqués par les nombres rationnels sont pleinement l'un avant l'autre. -/
theorem rationnels_marques {p q : ℚ} (h : p < q) :
    ligne.avant (constante p) (constante q) = ⊤ :=
  (avant_top _ _).mpr fun _ => Rat.cast_lt.mpr h

/-- Mais il n'y a jamais plus qu'une multitude dénombrable de points deux à deux distincts. -/
theorem distincts_denombrables (D : Set Grandeurs)
    (hD : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ligne.identite.eg x y = ⊥) : D.Countable := by
  choose k hk using fun x : Grandeurs => descriptible_de x 0
  have hinj : Function.Injective fun x : D => k x.1 := by
    intro x y hxy
    have hxy' : k x.1 = k y.1 := hxy
    by_contra hne
    have h1 : (0 : ℝ) ∈ ident x.1.1 y.1.1 := by
      show (0 : ℝ) ∈ interior {s : ℝ | x.1.1 s = y.1.1 s}
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hk x.1, hk y.1] with s h2 h3
      show x.1.1 s = y.1.1 s
      rw [h2, h3, hxy']
    exact pas_vide h1 (hD x.1 x.2 y.1 y.2 fun h => hne (Subtype.ext h))
  exact Set.countable_coe_iff.mp hinj.countable

end

end AutantDeParties
