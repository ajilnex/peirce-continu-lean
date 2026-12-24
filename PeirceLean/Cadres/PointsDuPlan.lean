import Mathlib

/-!
  Les points d'une surface n'ont aucune relation entre eux. Enquête E018.

  Peirce, 1898 (RLT 250), tire la ligne d'une loi de relation entre des individus, puis il passe
  aux surfaces : « Surfaces, or two dimensional continua, can also have singularities. » La même
  sorte de loi, entre points, peut-elle donner une surface ?

  On ne garde ici que ce qui ne dépend ni des longueurs ni des angles, c'est-à-dire ce que
  conserve toute déformation continue qu'on peut défaire continûment. Peirce appelle « topique »
  l'étude de ce qui reste alors.

  Ce que ce fichier démontre :
  - sur la droite, les points gardent une relation à trois places : l'un est entre les deux autres ;
  - dans le plan, ils n'en gardent aucune, quel que soit le nombre fini de places. On peut porter n
    points différents sur n autres points différents, quels qu'ils soient et dans n'importe quel
    ordre, par une déformation du plan entier. C'est un fait bien connu.

  Une loi de relation entre points peut donc donner une ligne. Elle ne dit rien d'une surface. Il
  faut alors une loi entre autre chose que des points : des lignes, ou des parties. Peirce ne passe
  d'ailleurs pas aux surfaces par une relation entre points : une surface est le lieu qu'une ligne
  peut occuper en se déplaçant (RLT 254).
-/

namespace PointsDuPlan

open Function

/-- Il y a une courbe continue qui prend des valeurs données en des endroits donnés. -/
theorem courbe {ι : Type} [Finite ι] {x : ι → ℝ} (hx : Injective x) (d : ι → ℝ) :
    ∃ P : ℝ → ℝ, Continuous P ∧ ∀ i, P (x i) = d i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact ⟨fun t => (Lagrange.interpolate Finset.univ x d).eval t, Polynomial.continuous _,
    fun i => Lagrange.eval_interpolate_at_node d hx.injOn (Finset.mem_univ i)⟩

/-- Faire glisser chaque verticale le long d'elle-même. -/
def monter {P : ℝ → ℝ} (hP : Continuous P) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1, z.2 + P z.1)
  invFun z := (z.1, z.2 - P z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Faire glisser chaque horizontale le long d'elle-même. -/
def pousser {Q : ℝ → ℝ} (hQ : Continuous Q) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1 + Q z.2, z.2)
  invFun z := (z.1 - Q z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Des points différents, en nombre fini, ne sont jamais deux sur une même verticale, une fois le
plan un peu penché. -/
theorem pencher {ι : Type} [Finite ι] {p : ι → ℝ × ℝ} (hp : Injective p) :
    ∃ s : ℝ, Injective fun i => (p i).1 + s * (p i).2 := by
  have h : ∀ᶠ s : ℝ in Filter.cofinite, ∀ i j,
      (p i).1 + s * (p i).2 = (p j).1 + s * (p j).2 → i = j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    · refine Filter.eventually_cofinite.mpr (Set.Subsingleton.finite ?_)
      intro s hs t ht
      have hs' : ¬ ((p i).1 + s * (p i).2 = (p j).1 + s * (p j).2 → i = j) := hs
      have ht' : ¬ ((p i).1 + t * (p i).2 = (p j).1 + t * (p j).2 → i = j) := ht
      have e1 : (p i).1 + s * (p i).2 = (p j).1 + s * (p j).2 := (Classical.not_imp.mp hs').1
      have e2 : (p i).1 + t * (p i).2 = (p j).1 + t * (p j).2 := (Classical.not_imp.mp ht').1
      have e3 : (s - t) * ((p i).2 - (p j).2) = 0 := by linarith
      rcases mul_eq_zero.mp e3 with e | e
      · linarith
      · have e4 : (p i).2 = (p j).2 := by linarith
        rw [e4] at e1
        exact absurd (hp (Prod.ext (by linarith) e4)) hij
  obtain ⟨s, hs⟩ := h.exists
  exact ⟨s, fun i j e => hs i j e⟩

/-- On peut ranger n points différents du plan sur une verticale, dans l'ordre qu'on veut. -/
theorem aligner {ι : Type} [Finite ι] {e : ι → ℝ} (he : Injective e) {p : ι → ℝ × ℝ}
    (hp : Injective p) : ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ i, h (p i) = (0, e i) := by
  obtain ⟨s, hs⟩ := pencher hp
  obtain ⟨P, hP, hP'⟩ := courbe hs fun i => e i - (p i).2
  obtain ⟨Q, hQ, hQ'⟩ := courbe he fun i => -((p i).1 + s * (p i).2)
  have hS : Continuous fun y : ℝ => s * y := by fun_prop
  refine ⟨((pousser hS).trans (monter hP)).trans (pousser hQ), fun i => ?_⟩
  have h1 : P ((p i).1 + s * (p i).2) = e i - (p i).2 := hP' i
  have h2 : Q (e i) = -((p i).1 + s * (p i).2) := hQ' i
  have h3 : (p i).2 + P ((p i).1 + s * (p i).2) = e i := by rw [h1]; ring
  change ((p i).1 + s * (p i).2 + Q ((p i).2 + P ((p i).1 + s * (p i).2)),
    (p i).2 + P ((p i).1 + s * (p i).2)) = _
  rw [h3, h2]
  simp

/-- Dans le plan, n points différents se portent sur n autres points différents, quels qu'ils
soient, par une déformation du plan entier. -/
theorem plan_sans_rang {ι : Type} [Finite ι] {p q : ι → ℝ × ℝ} (hp : Injective p)
    (hq : Injective q) : ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ i, h (p i) = q i := by
  obtain ⟨e, he⟩ : ∃ e : ι → ℝ, Injective e :=
    ⟨fun i => ((Finite.equivFin ι i : ℕ) : ℝ), fun i j h =>
      (Finite.equivFin ι).injective (Fin.ext (Nat.cast_injective h))⟩
  obtain ⟨f, hf⟩ := aligner he hp
  obtain ⟨g, hg⟩ := aligner he hq
  refine ⟨f.trans g.symm, fun i => ?_⟩
  change g.symm (f (p i)) = q i
  rw [hf, ← hg i]
  exact g.symm_apply_apply (q i)

/-- Une relation entre points du plan que conservent toutes les déformations ne dit rien : elle ne
dépend que de savoir quels points sont répétés. -/
theorem plan_muet {P : Type} [Finite P] {R : (P → ℝ × ℝ) → Prop}
    (hR : ∀ (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (v : P → ℝ × ℝ), R v ↔ R (h ∘ v)) {v w : P → ℝ × ℝ}
    (e : ∀ i j, v i = v j ↔ w i = w j) : R v ↔ R w := by
  have hc : ∀ z : Set.range v, ∃ i, v i = z := fun z => Set.mem_range.mp z.2
  choose c hc using hc
  have hq : Injective fun z : Set.range v => w (c z) := by
    intro z z' k
    have k' : v (c z) = v (c z') := (e _ _).mpr k
    rw [hc, hc] at k'
    exact Subtype.ext k'
  obtain ⟨h, hh⟩ := plan_sans_rang (p := fun z : Set.range v => (z : ℝ × ℝ))
    Subtype.val_injective hq
  have k : h ∘ v = w := funext fun i =>
    (hh ⟨v i, Set.mem_range_self i⟩).trans ((e _ _).mp (hc ⟨v i, Set.mem_range_self i⟩))
  rw [← k]
  exact hR h v

/-- Sur la droite : y est entre x et z. -/
def Entre (x y z : ℝ) : Prop := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

/-- Toute déformation de la droite conserve cette relation. -/
theorem droite_garde (h : ℝ ≃ₜ ℝ) (x y z : ℝ) : Entre x y z ↔ Entre (h x) (h y) (h z) := by
  unfold Entre
  rcases h.continuous.strictMono_of_inj h.injective with hm | hm
  · simp only [hm.lt_iff_lt]
  · simp only [hm.lt_iff_gt]
    tauto

/-- Et cette relation dit quelque chose : 1 est entre 0 et 2, et 0 n'est pas entre 1 et 2. -/
theorem droite_parle : Entre 0 1 2 ∧ ¬ Entre 1 0 2 := by
  unfold Entre
  norm_num

end PointsDuPlan
