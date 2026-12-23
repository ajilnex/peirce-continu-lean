/-
  Un univers continu (1896) et la première règle du continu parfait (1908).

  Peirce, mai 1896, manuscrit 787 (CP 2.339) :
  « The universe of a logical subject has always hitherto been assumed to be a discrete
  collection, so that the subject is an individual object or occasion. But in truth a
  universe may be continuous, so that there is no part of it of which every thing must be
  either wholly true or wholly false. For example, it is impossible to find a part of a
  surface which must be all one color. […] But the logic of continuous universes awaits
  investigation. »
  https://rayons.kenoseme.fr/lire/Peirce1931CollectedVolumes?page=622&passage=universe%20may%20be%20continuous%2C%20so%20that%20there%20is%20no%20part%20of%20it%20of%20which%20every%20thing%20must%20be%20either%20wholly%20true%20or%20wholly%20false.

  Peirce, mai 1908, première règle du continu parfait (CP 4.642) : « every part has parts ».
  https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1005&passage=of%20a%20perfect%20continuum%20is%20the%20absolute%20generality%20with%20which%20two%20rules%20hold%20good%2C%20first%2C%20that%20every%20part%20has%20parts

  Traduction. Les parties d'un univers forment une algèbre de Heyting `H`. Ce qu'on peut dire
  de l'univers est représenté par la partie où cela vaut, comme la couleur rouge par la région
  rouge. Une chose `P` est entièrement vraie d'une partie `U` si elle vaut partout dans `U`,
  et entièrement fausse de `U` si son refus vaut partout dans `U`.

  Résultat. Sous cette traduction, la définition de 1896 et la première règle de 1908 disent
  la même chose (`univers_continu_ssi`), que les parties obéissent ou non au tiers exclu.
  Un univers fait d'individus distincts n'est pas continu (`individus_univers_discret`).
  Et si l'univers est continu, et que ses parties obéissent au tiers exclu, il n'a aucun
  point (`univers_continu_booleen_sans_point`).
-/
import Mathlib
import PeirceLean.Parties.ContinuParfait
import PeirceLean.Parties.Dilemme1903

open TopologicalSpace

section

variable {H : Type*} [HeytingAlgebra H]

/-- `P` est **entièrement vrai** de la partie `U` : il vaut partout dans `U`. -/
def EntierementVrai (U P : H) : Prop := U ≤ P

/-- `P` est **entièrement faux** de la partie `U` : son refus vaut partout dans `U`. -/
def EntierementFaux (U P : H) : Prop := U ≤ Pᶜ

variable (H)

/-- Un univers est **continu**, au sens de 1896, s'il n'a aucune partie dont toute chose soit
entièrement vraie ou entièrement fausse. -/
def UniversContinu : Prop :=
  ∀ U : H, U ≠ ⊥ → ∃ P : H, ¬ EntierementVrai U P ∧ ¬ EntierementFaux U P

/-- La première règle de 1908 : toute partie a des parties, plus petites qu'elle. -/
def ToutePartieADesParties : Prop :=
  ∀ U : H, U ≠ ⊥ → ∃ V : H, V ≠ ⊥ ∧ V < U

/-- L'univers continu de 1896 est celui qui suit la première règle de 1908. -/
theorem univers_continu_ssi : UniversContinu H ↔ ToutePartieADesParties H := by
  constructor
  · intro h U hU
    obtain ⟨P, hvrai, hfaux⟩ := h U hU
    refine ⟨U ⊓ P, fun h0 => hfaux ?_, lt_of_le_of_ne inf_le_left fun he => hvrai ?_⟩
    · exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h0)
    · exact inf_eq_left.mp he
  · intro h U hU
    obtain ⟨V, hV, hlt⟩ := h U hU
    refine ⟨V, fun hvrai => ?_, fun hfaux => hV ?_⟩
    · exact absurd (lt_of_lt_of_le hlt hvrai) (lt_irrefl V)
    · exact le_compl_self.mp (hlt.le.trans hfaux)

end

/-- Un univers fait d'individus distincts, dont toute collection est une partie, n'est pas
continu : de la partie réduite à un individu, toute chose est entièrement vraie ou
entièrement fausse. -/
theorem individus_univers_discret (A : Type*) [Nonempty A] : ¬ UniversContinu (Set A) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  intro h
  obtain ⟨P, hvrai, hfaux⟩ := h ({a} : Set A) (Set.singleton_nonempty a).ne_empty
  by_cases ha : a ∈ P
  · exact hvrai (Set.singleton_subset_iff.mpr ha)
  · exact hfaux (Set.singleton_subset_iff.mpr (Set.mem_compl ha))

/-- Les parties ouvertes de la ligne de l'analyse forment un univers continu, au sens de 1896.
Ce sens ne suffit donc pas à distinguer Peirce de Cantor. -/
theorem droite_univers_continu : UniversContinu (Opens ℝ) :=
  (univers_continu_ssi (Opens ℝ)).mpr fun U hU => by
    obtain ⟨V, hV, hlt⟩ := droite_toute_partie_a_des_parties U hU
    exact ⟨V, hV.ne', hlt⟩

/-- Si l'univers est continu, et si ses parties obéissent au tiers exclu, il n'a aucun point. -/
theorem univers_continu_booleen_sans_point {B : Type*} [CompleteBooleanAlgebra B]
    (h : UniversContinu B) : IsEmpty (FrameHom B Prop) :=
  pas_de_point fun U hU => by
    obtain ⟨V, hV, hlt⟩ := (univers_continu_ssi B).mp h U hU
    exact ⟨V, bot_lt_iff_ne_bot.mpr hV, hlt⟩
