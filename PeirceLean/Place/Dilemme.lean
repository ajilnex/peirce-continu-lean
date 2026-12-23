import PeirceLean.Place.Ligne

/-!
  Le dilemme de la place et de la coupure. Enquête E012.
-/

namespace Place

/-- Couper la ligne sans toucher à aucun point : la partager en deux parties non vides, dont
la première n'a pas de dernier point et la seconde pas de premier. -/
structure CoupureLibre (L : Type*) [LinearOrder L] (A : Set L) : Prop where
  gauche : A.Nonempty
  droite : Aᶜ.Nonempty
  avant : ∀ a ∈ A, ∀ b ∈ Aᶜ, a < b
  sans_dernier : ∀ a ∈ A, ∃ a' ∈ A, a < a'
  sans_premier : ∀ b ∈ Aᶜ, ∃ b' ∈ Aᶜ, b' < b

/-- La demande de NEM 3:94, réduite aux séries dénombrables : entre une suite croissante et
tout point qui est après elle, il y a encore un point. -/
def PlaceAvantLimite (L : Type*) [LinearOrder L] : Prop :=
  ∀ (a : ℕ → L) (b : L), StrictMono a → (∀ n, a n < b) → ∃ x, (∀ n, a n < x) ∧ x < b

/-- S'il y a de la place avant chaque limite, la ligne se coupe sans qu'on touche à aucun
point. -/
theorem place_donne_coupure_libre {L : Type*} [LinearOrder L] (hL : PlaceAvantLimite L)
    (a : ℕ → L) (ha : StrictMono a) (b : L) (hb : ∀ n, a n < b) :
    CoupureLibre L {x | ∃ n, x < a n} := by
  refine ⟨⟨a 0, 1, ha Nat.zero_lt_one⟩, ⟨b, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact lt_asymm hn (hb n)
  · rintro x ⟨n, hn⟩ y hy
    exact lt_of_lt_of_le hn (not_lt.mp fun h => hy ⟨n, h⟩)
  · rintro x ⟨n, hn⟩
    exact ⟨a n, ⟨n + 1, ha (Nat.lt_succ_self n)⟩, hn⟩
  · intro y hy
    have hy' : ∀ n, a n < y := fun n =>
      lt_of_lt_of_le (ha (Nat.lt_succ_self n)) (not_lt.mp fun h => hy ⟨n + 1, h⟩)
    obtain ⟨x, hx1, hx2⟩ := hL a y ha hy'
    refine ⟨x, ?_, hx2⟩
    rintro ⟨n, hn⟩
    exact lt_asymm hn (hx1 n)

/-- Le dilemme. Sur une ligne faite de points distincts et rangés en ordre linéaire, dès
qu'une suite croissante est suivie d'un point, on ne peut pas avoir à la fois de la place
avant chaque limite et l'impossibilité de couper sans toucher à un point. -/
theorem dilemme {L : Type*} [LinearOrder L] (a : ℕ → L) (ha : StrictMono a) (b : L)
    (hb : ∀ n, a n < b) : ¬ (PlaceAvantLimite L ∧ ∀ A, ¬ CoupureLibre L A) :=
  fun ⟨h1, h2⟩ => h2 _ (place_donne_coupure_libre h1 a ha b hb)

/-- Première branche : la droite réelle ne se coupe pas librement… -/
theorem reels_sans_coupure_libre (A : Set ℝ) : ¬ CoupureLibre ℝ A := by
  intro h
  obtain ⟨b, hb⟩ := h.droite
  have hbdd : BddAbove A := ⟨b, fun a ha => (h.avant a ha b hb).le⟩
  by_cases hs : sSup A ∈ A
  · obtain ⟨a', ha', hlt⟩ := h.sans_dernier _ hs
    exact absurd (le_csSup hbdd ha') (not_le.mpr hlt)
  · obtain ⟨b', hb', hlt⟩ := h.sans_premier _ hs
    exact absurd (csSup_le h.gauche fun a ha => (h.avant a ha b' hb').le) (not_le.mpr hlt)

/-- … et n'a donc pas de place avant chaque limite. -/
theorem reels_sans_place_avant_limite : ¬ PlaceAvantLimite ℝ := fun h =>
  dilemme (fun n : ℕ => -(1 / ((n : ℝ) + 1)))
    (strictMono_nat_of_lt_succ fun n => by
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have h3 := one_div_lt_one_div_of_lt h1 h2
      show -(1 / ((n : ℝ) + 1)) < -(1 / (((n + 1 : ℕ) : ℝ) + 1))
      linarith)
    0 (fun n => by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      show -(1 / ((n : ℝ) + 1)) < 0
      linarith)
    ⟨h, reels_sans_coupure_libre⟩

theorem PlaceEntre.avant_limite {L : Type 1} [LinearOrder L] (hL : PlaceEntre L) :
    PlaceAvantLimite L := by
  intro a b _ hb
  obtain ⟨x, h1, h2⟩ := hL ℕ Unit a (fun _ => b) (fun n _ => hb n)
  exact ⟨x, h1, h2 ()⟩

/-- Seconde branche : une ligne où il y a toujours de la place se coupe librement. -/
theorem place_se_coupe_librement {L : Type 1} [LinearOrder L] (hL : PlaceEntre L) :
    ∃ A, CoupureLibre L A := by
  obtain ⟨x0, -, -⟩ := hL Empty Empty (fun i => i.elim) (fun i => i.elim) (fun i _ => i.elim)
  have hs : ∀ x : L, ∃ y, x < y := fun x => by
    obtain ⟨y, hy, -⟩ := hL Unit Empty (fun _ => x) (fun i => i.elim) (fun _ i => i.elim)
    exact ⟨y, hy ()⟩
  choose s hs using hs
  have ha : StrictMono (fun n : ℕ => s^[n] x0) := strictMono_nat_of_lt_succ fun n => by
    show s^[n] x0 < s^[n + 1] x0
    rw [Function.iterate_succ_apply']
    exact hs _
  obtain ⟨b, hb, -⟩ := hL ℕ Empty (fun n => s^[n] x0) (fun i => i.elim) (fun _ i => i.elim)
  exact ⟨_, place_donne_coupure_libre hL.avant_limite _ ha b hb⟩

theorem ligne_se_coupe_librement : ∃ A, CoupureLibre Ligne A :=
  place_se_coupe_librement ligne_a_de_la_place

end Place
