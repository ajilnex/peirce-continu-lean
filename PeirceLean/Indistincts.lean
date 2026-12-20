import Mathlib

/-!
  Des individus « ni identiques ni distincts ». Enquête E009.

  Dans un modèle classique (le monde ambiant de Lean, ou toute algèbre booléenne de valeurs
  de vérité), un individu qui n'est pas distinct d'un autre lui est identique :
  `booleen_pas_distincts_donc_identiques`.

  Dans un ensemble à valeurs dans une algèbre de Heyting (un « Ω-ensemble » au sens de
  Fourman et Scott), l'égalité de deux individus a une valeur de vérité qui peut être
  intermédiaire. Ici Ω = les ouverts de la droite réelle, et la valeur de « a = b » est
  D = ℝ ∖ {0}. Alors :
  * « a = b » ne vaut pas partout (`ni_identiques`) ;
  * « a ≠ b », c'est-à-dire ¬(a = b), ne vaut nulle part (`ni_distincts`) ;
  * donc ¬¬(a = b) vaut partout (`pas_pas_identiques`).
  C'est une preuve de cohérence : l'idée d'individus qui ne sont pas distincts sans être
  identiques n'est pas contradictoire, pourvu que la logique interne soit intuitionniste.
-/

open TopologicalSpace

namespace Indistincts

/-- La droite privée de 0, comme ouvert. -/
def D : Opens ℝ := ⟨{(0 : ℝ)}ᶜ, isOpen_compl_singleton⟩

/-- Un ouvert de la droite contenu dans {0} est vide. -/
theorem ouvert_dans_zero (V : Opens ℝ) (h : ∀ x ∈ (V : Set ℝ), x = 0) : V = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  exfalso
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp V.isOpen x hx
  have hy : x + ε / 2 ∈ (V : Set ℝ) := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    simp [abs_of_pos (half_pos hε)]
    linarith)
  have h1 := h x hx
  have h2 := h _ hy
  linarith

theorem D_ne_top : D ≠ ⊤ := by
  intro h
  have : (0 : ℝ) ∈ (D : Set ℝ) := by rw [h]; simp
  exact this rfl

theorem compl_D : Dᶜ = ⊥ := by
  apply ouvert_dans_zero
  intro x hx
  by_contra hne
  have hD : x ∈ (D : Set ℝ) := hne
  have hm : x ∈ ((D ⊓ Dᶜ : Opens ℝ) : Set ℝ) := by
    rw [Opens.coe_inf]; exact ⟨hD, hx⟩
  rw [inf_compl_self] at hm
  simp at hm

/-- Deux individus, a et b. -/
inductive Individu
  | a
  | b
  deriving DecidableEq

open Individu

/-- L'égalité à valeurs dans les ouverts : chacun est pleinement égal à soi ; a et b sont
égaux sur D. -/
def egal (i j : Individu) : Opens ℝ := if i = j then ⊤ else D

/-- Les axiomes d'un Ω-ensemble : symétrie et transitivité. -/
theorem egal_symm (i j : Individu) : egal i j = egal j i := by
  cases i <;> cases j <;> rfl

theorem egal_trans (i j k : Individu) : egal i j ⊓ egal j k ≤ egal i k := by
  cases i <;> cases j <;> cases k <;> simp [egal]

theorem ni_identiques : egal a b ≠ ⊤ := by
  simpa [egal] using D_ne_top

theorem ni_distincts : (egal a b)ᶜ = ⊥ := by
  simpa [egal] using compl_D

theorem pas_pas_identiques : (egal a b)ᶜᶜ = ⊤ := by
  rw [ni_distincts, compl_bot]

/-- Contraste : dans une algèbre booléenne, ce qui n'est pas distinct est identique. -/
theorem booleen_pas_distincts_donc_identiques {B : Type*} [BooleanAlgebra B] (e : B)
    (h : eᶜ = ⊥) : e = ⊤ :=
  compl_eq_bot.mp h

/-! Le raisonnement de Peirce (RLT 158-159) et l'argument de Lawvere.

  Peirce reprend l'argument diagonal de Cantor : une collection d'individus distincts ne peut
  pas être aussi multitudinaire que la collection de ses sous-collections possibles. Il en
  conclut qu'une collection aussi grande doit être faite d'individus qui ont perdu leur
  identité distincte.

  Question : suffit-il de rendre l'identité graduée (valeurs dans une algèbre de Heyting)
  pour échapper à Cantor ? Non. L'argument diagonal, sous la forme que lui donne Lawvere,
  n'utilise pas le tiers exclu : il vaut pour des sous-collections à valeurs dans les
  ouverts de la droite (`cantor_heyting`). -/

/-- Théorème du point fixe de Lawvere (forme élémentaire). -/
theorem lawvere {A B : Type*} (f : A → A → B) (hf : Function.Surjective f) (g : B → B) :
    ∃ b, g b = b := by
  obtain ⟨a, ha⟩ := hf (fun x => g (f x x))
  exact ⟨f a a, (congrFun ha a).symm⟩

/-- Aucune collection n'est aussi multitudinaire que ses sous-collections à valeurs dans les
ouverts de la droite : pas de surjection de A sur A → Opens ℝ. -/
theorem cantor_heyting (A : Type*) (f : A → A → Opens ℝ) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨x, hx⟩ := lawvere f hf compl
  have h1 : x = ⊥ := by
    have h := inf_compl_self x
    rwa [hx, inf_idem] at h
  have h2 : (⊤ : Opens ℝ) = ⊥ := by
    rw [← compl_bot, ← h1, hx]
  have h0 : (0 : ℝ) ∈ ((⊤ : Opens ℝ) : Set ℝ) := by simp
  rw [h2] at h0
  simp at h0

end Indistincts
