import PeirceLean.Connexion.PlacePotentielle

/-!
  Que vaut un énoncé à l'instant, ou au point, où les choses changent ? Enquête E014.

  Peirce donne deux fois la même règle. Vers 1900, pour le temps : « Since an instant does not
  exist separately, nothing is true except by being true throughout some neighborhood of time. »
  (MS 144, transcrit par Schmidt 2020, p. 69.) En 1909, pour une tache d'encre : au bord, un point
  n'est ni noirci ni non noirci, « since these predicates refer to the area about S » (MS 339,
  transcrit par Lane 2018).

  On traduit la règle telle quelle, puis on en tire ce qu'elle dit du refus d'un énoncé, du
  changement soudain (« an absurd phrase »), et des tables à trois valeurs de 1909.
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

/-! ### Les trois valeurs de 1909 -/

/-- Les trois valeurs de la logique triadique de 1909 (MS 339) : vrai, faux, à la limite. -/
inductive Valeur where
  | V : Valeur
  | F : Valeur
  | L : Valeur

open Classical in
/-- La valeur d'un énoncé en un point, selon la règle du voisinage : vrai si l'énoncé vaut tout
autour, faux si son refus vaut tout autour, à la limite dans les autres cas. -/
def valeur (U : Opens ℝ) (t : ℝ) : Valeur :=
  if t ∈ U then Valeur.V else if t ∈ Uᶜ then Valeur.F else Valeur.L

theorem valeur_vrai {U : Opens ℝ} {t : ℝ} (h : t ∈ U) : valeur U t = Valeur.V := by
  unfold valeur
  rw [ite_eq_left h]

theorem valeur_faux {U : Opens ℝ} {t : ℝ} (h : t ∈ Uᶜ) : valeur U t = Valeur.F := by
  have h1 : t ∉ U := by
    intro h2
    have h3 : t ∈ U ⊓ Uᶜ := Opens.mem_inf.mpr ⟨h2, h⟩
    exact PlaceEtCohesion.pas_vide h3 (inf_compl_self U)
  unfold valeur
  rw [ite_eq_right h1, ite_eq_left h]

theorem valeur_limite {U : Opens ℝ} {t : ℝ} (h1 : t ∉ U) (h2 : t ∉ Uᶜ) :
    valeur U t = Valeur.L := by
  unfold valeur
  rw [ite_eq_right h1, ite_eq_right h2]

theorem valeur_jamais (t : ℝ) : valeur ⊥ t = Valeur.F := by
  apply valeur_faux
  rw [compl_bot]
  exact Opens.mem_top t

/-- « Midi est passé » a pour refus « il n'est pas encore midi ». -/
theorem refus_apres (m : ℝ) : (autour fun t => m < t)ᶜ = (autour fun t => t < m) := by
  apply Opens.ext
  rw [Opens.coe_compl_eq_interior_compl, autour_apres, autour_avant, Set.compl_Ioi]
  exact interior_Iic

/-- À midi, « il n'est pas encore midi » est à la limite. -/
theorem avant_a_la_limite (m : ℝ) : valeur (autour fun t => t < m) m = Valeur.L := by
  obtain ⟨h1, h2, h3, -⟩ := pas_encore_midi m
  refine valeur_limite h2 ?_
  rw [h1]
  exact h3

/-- À midi, son refus est à la limite aussi. -/
theorem refus_a_la_limite (m : ℝ) : valeur (autour fun t => t < m)ᶜ m = Valeur.L := by
  obtain ⟨h1, h2, h3, -⟩ := pas_encore_midi m
  rw [h1]
  refine valeur_limite h3 ?_
  rw [refus_apres]
  exact h2

/-- Aucune table à trois valeurs ne donne la valeur de « p et q ». À midi, « il n'est pas encore
midi » et « midi est passé » sont tous deux à la limite. Or « il n'est pas encore midi, et il n'est
pas encore midi » reste à la limite, tandis que « il n'est pas encore midi, et midi est passé » est
faux, puisqu'il ne vaut nulle part autour de midi. Une même entrée de la table devrait donner deux
valeurs. L'argument est celui de Kit Fine contre les tables, à propos du vague (1975, p. 269-270). -/
theorem pas_de_table_pour_et (T : Valeur → Valeur → Valeur) :
    ¬ ∀ (U W : Opens ℝ) (t : ℝ), valeur (U ⊓ W) t = T (valeur U t) (valeur W t) := by
  intro hT
  have h1 := hT (autour fun t => t < 0) (autour fun t => t < 0) 0
  have h2 := hT (autour fun t => t < 0) (autour fun t => t < 0)ᶜ 0
  rw [inf_idem, avant_a_la_limite] at h1
  rw [inf_compl_self, valeur_jamais, avant_a_la_limite, refus_a_la_limite, ← h1] at h2
  cases h2

theorem autour_autre (m : ℝ) : ((autour fun t => t ≠ m : Opens ℝ) : Set ℝ) = {m}ᶜ :=
  isOpen_compl_singleton.interior_eq

/-- « Ce n'est pas midi » n'est jamais refusé : on ne trouve aucune durée où ce soit midi. -/
theorem refus_autre (m : ℝ) : (autour fun t => t ≠ m)ᶜ = ⊥ := by
  apply Opens.ext
  rw [Opens.coe_compl_eq_interior_compl, autour_autre, compl_compl, Opens.coe_bot]
  exact interior_singleton m

theorem autre_a_la_limite (m : ℝ) : valeur (autour fun t => t ≠ m) m = Valeur.L := by
  refine valeur_limite ?_ ?_
  · intro h
    have h1 : m ∈ ((autour fun t => t ≠ m : Opens ℝ) : Set ℝ) := h
    rw [autour_autre] at h1
    exact h1 rfl
  · rw [refus_autre]
    intro h
    exact PlaceEtCohesion.pas_vide h rfl

/-- Aucune table ne donne non plus la valeur de « non p ». À midi, « il n'est pas encore midi » et
« ce n'est pas midi » sont à la limite. Mais le refus du premier l'est aussi, tandis que le refus
du second est faux. -/
theorem pas_de_table_pour_non (T : Valeur → Valeur) :
    ¬ ∀ (U : Opens ℝ) (t : ℝ), valeur Uᶜ t = T (valeur U t) := by
  intro hT
  have h1 := hT (autour fun t => t < 0) 0
  have h2 := hT (autour fun t => t ≠ 0) 0
  rw [refus_a_la_limite, avant_a_la_limite] at h1
  rw [refus_autre, valeur_jamais, autre_a_la_limite, ← h1] at h2
  cases h2

/-- La table de 1909 que Peirce note Θ : vrai si l'un des deux est vrai, faux si les deux sont
faux, à la limite dans les autres cas (Fisch et Turquette 1966, p. 76). -/
def Theta : Valeur → Valeur → Valeur
  | Valeur.V, _ => Valeur.V
  | Valeur.F, x => x
  | Valeur.L, Valeur.V => Valeur.V
  | Valeur.L, Valeur.F => Valeur.L
  | Valeur.L, Valeur.L => Valeur.L

/-- Pour « p ou q », la table Θ de Peirce est la bonne. -/
theorem table_pour_ou (U W : Opens ℝ) (t : ℝ) :
    valeur (U ⊔ W) t = Theta (valeur U t) (valeur W t) := by
  have hcompl : t ∈ (U ⊔ W)ᶜ ↔ t ∈ Uᶜ ∧ t ∈ Wᶜ := by
    rw [compl_sup, Opens.mem_inf]
  by_cases h1 : t ∈ U
  · rw [valeur_vrai h1, valeur_vrai (Opens.mem_sup.mpr (Or.inl h1))]
    rfl
  · by_cases h2 : t ∈ W
    · rw [valeur_vrai h2, valeur_vrai (Opens.mem_sup.mpr (Or.inr h2))]
      cases valeur U t <;> rfl
    · have h3 : t ∉ U ⊔ W := fun h => (Opens.mem_sup.mp h).elim h1 h2
      by_cases h4 : t ∈ Uᶜ
      · by_cases h5 : t ∈ Wᶜ
        · rw [valeur_faux h4, valeur_faux h5, valeur_faux (hcompl.mpr ⟨h4, h5⟩)]
          rfl
        · rw [valeur_faux h4, valeur_limite h2 h5,
            valeur_limite h3 fun h => h5 (hcompl.mp h).2]
          rfl
      · by_cases h5 : t ∈ Wᶜ
        · rw [valeur_limite h1 h4, valeur_faux h5,
            valeur_limite h3 fun h => h4 (hcompl.mp h).1]
          rfl
        · rw [valeur_limite h1 h4, valeur_limite h2 h5,
            valeur_limite h3 fun h => h4 (hcompl.mp h).1]
          rfl

end

end Instant
