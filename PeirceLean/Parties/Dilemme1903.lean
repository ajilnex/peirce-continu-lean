/-
  Le dilemme de 1903 : pas de points, ou pas de tiers exclu.

  Peirce, note marginale du 18 septembre 1903 (CP 6.168) :
  « Now if we are to accept the common sense idea of continuity (after correcting its
  vagueness and fixing it to mean something) we must either say that a continuous line
  contains no points or we must say that the principle of excluded middle does not hold
  of these points. »
  https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=599&passage=Kant%E2%80%99s%20real%20definition%20implies%20that%20a%20continuous%20line%20contains%20no%20points.%20Now%20if%20we%20are%20to%20accept%20the%20common

  Premier membre (pas de points) : `pas_de_point` dans ContinuParfait.lean, pour une algèbre
  de parties *booléenne* (où le tiers exclu vaut pour les parties).

  Second membre, ici : les ouverts de la droite réelle forment une algèbre de Heyting
  (un cadre) qui n'est pas booléenne. Toute partie y a des parties, et pourtant il y a des
  points ; en revanche le tiers exclu échoue pour les parties : U ⊔ ¬U ≠ ⊤, et ce qui manque
  est précisément le point de coupure 0.

  Leçon : dans `pas_de_point`, c'est le caractère booléen des parties, et non la seule règle
  « toute partie a des parties », qui chasse les points. Le choix booléen ou heytingien
  décide entre les deux membres du dilemme de Peirce.
-/
import Mathlib

open TopologicalSpace

/-- Toute partie (ouverte non vide) de la droite a des parties propres. -/
theorem droite_toute_partie_a_des_parties (U : Opens ℝ) (hU : U ≠ ⊥) :
    ∃ V : Opens ℝ, ⊥ < V ∧ V < U := by
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty U).1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  let V : Opens ℝ := ⟨(U : Set ℝ) \ {x}, U.isOpen.sdiff isClosed_singleton⟩
  have hd : dist (x + ε / 2) x = ε / 2 := by
    rw [Real.dist_eq]
    simp [abs_of_pos (half_pos hε)]
  have hy : x + ε / 2 ∈ (V : Set ℝ) := by
    refine ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, hd]
      exact half_lt_self hε
    · intro h
      have : x + ε / 2 = x := h
      linarith
  refine ⟨V, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot]
    intro h
    have h' : x + ε / 2 ∈ ((⊥ : Opens ℝ) : Set ℝ) := by rw [← h]; exact hy
    simp at h'
  · refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp Set.sdiff_subset) ?_
    intro h
    have h' : x ∈ (V : Set ℝ) := by rw [h]; exact hx
    exact h'.2 rfl

/-- Et pourtant la droite a des points : être en 0 est un point du cadre des ouverts. -/
theorem la_droite_a_des_points : Nonempty (FrameHom (Opens ℝ) Prop) :=
  ⟨{ toFun := fun U => (0 : ℝ) ∈ U
     map_inf' := by intro U V; simp
     map_top' := by simp
     map_sSup' := by
       intro S
       simp [Opens.mem_sSup]
       constructor
       · rintro ⟨u, hu, h⟩
         exact ⟨_, ⟨u, hu, Iff.rfl⟩, h⟩
       · rintro ⟨p, ⟨u, hu, hup⟩, h⟩
         exact ⟨u, hu, hup.mpr h⟩ }⟩

/-- Le tiers exclu échoue pour les parties : la demi-droite ouverte U = ]0, +∞[ et sa
négation (l'intérieur de son complément, ]−∞, 0[) ne recouvrent pas la droite. -/
theorem tiers_exclu_echoue :
    let U : Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩
    U ⊔ Uᶜ ≠ ⊤ := by
  intro U h
  have h0 : (0 : ℝ) ∈ ((U ⊔ Uᶜ : Opens ℝ) : Set ℝ) := by rw [h]; simp
  rw [Opens.coe_sup] at h0
  rcases h0 with h1 | h2
  · simp [U] at h1
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (Uᶜ).isOpen 0 h2
    have hin : ε / 2 ∈ ((Uᶜ : Opens ℝ) : Set ℝ) := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [abs_of_pos (half_pos hε)]
      linarith)
    have hU : ε / 2 ∈ (U : Set ℝ) := by simp [U]; linarith
    have hm : ε / 2 ∈ ((U ⊓ Uᶜ : Opens ℝ) : Set ℝ) := by
      rw [Opens.coe_inf]
      exact ⟨hU, hin⟩
    rw [inf_compl_self] at hm
    simp at hm
