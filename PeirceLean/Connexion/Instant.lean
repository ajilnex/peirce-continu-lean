import PeirceLean.Connexion.PlacePotentielle

/-!
  Être vrai dans un temps continu. Enquête E014.

  « Since an instant does not exist separately, nothing is true except by being true throughout
  some neighborhood of time. » (MS 144, transcrit par Schmidt 2020, p. 69)

  L'exemple de Peirce est l'énoncé « il n'est pas encore midi ». On le traduit tel quel, puis on
  en tire ce qu'il dit du changement soudain, « an absurd phrase ».
-/

open TopologicalSpace

namespace Instant

noncomputable section

/-- Un énoncé daté, corrigé comme Peirce le demande : il ne vaut à un instant que s'il vaut dans
tout un voisinage de cet instant. -/
def autour (p : ℝ → Prop) : Opens ℝ := ⟨interior {t | p t}, isOpen_interior⟩

theorem mem_autour (p : ℝ → Prop) (t : ℝ) : t ∈ autour p ↔ {s | p s} ∈ nhds t :=
  mem_interior_iff_mem_nhds

/-- L'énoncé corrigé est le plus large de ceux qui ne valent que dans un voisinage et qui
entraînent l'énoncé de départ. -/
theorem autour_plus_large (p : ℝ → Prop) (U : Opens ℝ) : U ≤ autour p ↔ ∀ t ∈ U, p t := by
  constructor
  · intro h t ht
    have h1 : t ∈ interior {s | p s} := h ht
    exact interior_subset h1
  · intro h t ht
    exact mem_interior.mpr ⟨U, fun s hs => h s hs, U.isOpen, ht⟩

theorem autour_avant (m : ℝ) : ((autour fun t => t < m : Opens ℝ) : Set ℝ) = Set.Iio m :=
  isOpen_Iio.interior_eq

theorem autour_apres (m : ℝ) : ((autour fun t => m < t : Opens ℝ) : Set ℝ) = Set.Ioi m :=
  isOpen_Ioi.interior_eq

/-- L'exemple de Peirce. Une fois corrigé, « il n'est pas encore midi » a pour refus « midi est
passé », pris lui aussi dans tout un voisinage. À midi, ni l'un ni l'autre ne vaut. Et il n'y a
aucun moment où il soit midi : « no instantaneous noon exists as a distinct part of time ». -/
theorem pas_encore_midi (m : ℝ) :
    (autour fun t => t < m)ᶜ = (autour fun t => m < t) ∧
      (m ∉ autour fun t => t < m) ∧ (m ∉ autour fun t => m < t) ∧
      (autour fun t => t = m) = ⊥ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Opens.ext
    rw [Opens.coe_compl_eq_interior_compl, autour_avant, autour_apres, Set.compl_Iio]
    exact interior_Ici
  · intro h
    have h1 : m ∈ ((autour fun t => t < m : Opens ℝ) : Set ℝ) := h
    rw [autour_avant] at h1
    exact lt_irrefl m h1
  · intro h
    have h1 : m ∈ ((autour fun t => m < t : Opens ℝ) : Set ℝ) := h
    rw [autour_apres] at h1
    exact lt_irrefl m h1
  · apply Opens.ext
    rw [Opens.coe_bot]
    show interior {t : ℝ | t = m} = ∅
    exact interior_singleton m

/-- Pas de changement soudain. Un énoncé qui obéit au tiers exclu à tous les instants ne change
jamais : il vaut toujours, ou il ne vaut jamais. Ce qui change échappe donc au tiers exclu. -/
theorem pas_de_changement_soudain (U : Opens ℝ) (h : U ⊔ Uᶜ = ⊤) : U = ⊤ ∨ U = ⊥ := by
  rcases PlaceEtCohesion.occasions_connexes h (inf_compl_self U) with h1 | h1
  · exact Or.inl h1
  · have h2 := inf_compl_self U
    rw [h1, inf_top_eq] at h2
    exact Or.inr h2

/-- Le présent, pris comme une grandeur : à chaque instant, sa valeur est cet instant. -/
def present : C(ℝ, ℝ) := ContinuousMap.id ℝ

/-- Un instant assigné une fois pour toutes, par exemple midi. -/
def fixe (m : ℝ) : C(ℝ, ℝ) := ContinuousMap.const ℝ m

/-- Le présent n'est aucun instant assigné : jamais, pendant aucune durée, il ne se confond avec
l'un d'eux. -/
theorem present_non_assigne (m : ℝ) : PlaceEtCohesion.ident present (fixe m) = ⊥ :=
  (pas_encore_midi m).2.2.2

/-- Le présent est un point général, placé comme le triangle en général de Peirce (CP 5.505). Si
x est avant b, « le présent est après x, ou avant b » est toujours vrai, alors qu'aucun des deux
membres n'est toujours vrai ; et les deux membres valent ensemble entre x et b. -/
theorem present_general {x b : ℝ} (h : x < b) :
    PlaceEtCohesion.avant (fixe x) present ⊔ PlaceEtCohesion.avant present (fixe b) = ⊤ ∧
      PlaceEtCohesion.avant (fixe x) present ≠ ⊤ ∧
      PlaceEtCohesion.avant present (fixe b) ≠ ⊤ ∧
      PlaceEtCohesion.avant (fixe x) present ⊓ PlaceEtCohesion.avant present (fixe b) ≠ ⊥ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro t _
    rw [Opens.mem_sup]
    rcases lt_or_ge x t with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (lt_of_le_of_lt h1 h)
  · intro h1
    have h2 : x < x := (PlaceEtCohesion.avant_top _ _).mp h1 x
    exact lt_irrefl x h2
  · intro h1
    have h2 : b < b := (PlaceEtCohesion.avant_top _ _).mp h1 b
    exact lt_irrefl b h2
  · refine PlaceEtCohesion.pas_vide (t := (x + b) / 2) (Opens.mem_inf.mpr ⟨?_, ?_⟩)
    · show x < (x + b) / 2
      linarith
    · show (x + b) / 2 < b
      linarith

end

end Instant
