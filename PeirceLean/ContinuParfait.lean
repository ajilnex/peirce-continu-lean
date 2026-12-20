/-
  Le continu parfait de 1908 et la topologie sans points.

  Peirce, addendum du 26 mai 1908 à « Some Amazing Mazes, Fourth Curiosity » (CP 4.642) :
  « my notion of the essential character of a perfect continuum is the absolute generality
  with which two rules hold good, first, that every part has parts; and second, that every
  sufficiently small part has the same mode of immediate connection with others as every
  other has. »
  https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1005&passage=of%20a%20perfect%20continuum%20is%20the%20absolute%20generality%20with%20which%20two%20rules%20hold%20good%2C%20first%2C%20that%20every%20part%20has%20parts

  Peirce, « Supplement », manuscrit du 24 mai 1908 (PMSW 222), sur les points d'une ligne :
  « my own theory nowise necessitates there being more, or upon there necessarily being
  any at all »
  https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=267&passage=line%2C%20surface%2C%20or%20solid%2C%20my%20own%20theory%20nowise%20necessitates%20there%20being%20more%2C%20or%20upon%20there%20necessarily%20being%20any%20at%20all

  Traduction retenue ici (une parmi d'autres, voir JOURNAL.md) : les parties d'un continu
  forment une algèbre de Boole complète (on peut réunir et intersecter des parties,
  prendre le complément). La règle (1) devient : l'algèbre n'a pas d'atome.
  Un « point » est ce qu'est un point en topologie sans points (locales) : un morphisme de
  cadres vers Prop, c'est-à-dire une manière cohérente de dire, pour chaque partie,
  si le point y est.

  Théorème : si toute partie a des parties, il n'y a aucun point.
  La règle (2) n'est pas utilisée. Mais la règle (1) ne suffit pas seule : le caractère
  *booléen* des parties (tiers exclu pour les parties) est indispensable. Pour les ouverts de
  la droite, qui forment une algèbre de Heyting, toute partie a des parties et il y a pourtant
  des points (voir Dilemme1903.lean).
-/
import Mathlib

theorem pas_de_point {B : Type*} [CompleteBooleanAlgebra B]
    (toute_partie_a_des_parties : ∀ a : B, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a) :
    IsEmpty (FrameHom B Prop) := by
  refine ⟨fun f => ?_⟩
  have hbot : ¬ f ⊥ := by simp
  have hdisj : ∀ a : B, f a ∨ f aᶜ := by
    intro a
    have h1 : f (a ⊔ aᶜ) := by simp
    rw [map_sup] at h1
    exact h1
  have hcontra : ∀ a : B, f a → f aᶜ → False := by
    intro a ha hac
    have h2 : f (a ⊓ aᶜ) := by
      rw [map_inf]
      exact ⟨ha, hac⟩
    simp at h2
  -- m : la plus petite partie qui contient le point
  set m : B := sInf {a | f a} with hm
  have hm' : f m := by
    rcases hdisj m with h | h
    · exact h
    · exfalso
      rw [hm, compl_sInf', map_sSup] at h
      simp only [sSup_Prop_eq, Set.mem_image, Set.mem_setOf_eq] at h
      obtain ⟨q, ⟨c, ⟨a, ha, rfl⟩, rfl⟩, hq⟩ := h
      exact hcontra a ha hq
  have hm0 : m ≠ ⊥ := by
    intro h
    rw [h] at hm'
    exact hbot hm'
  obtain ⟨b, hb0, hbm⟩ := toute_partie_a_des_parties m hm0
  rcases hdisj b with h | h
  · exact lt_irrefl m (lt_of_le_of_lt (sInf_le (show b ∈ {a | f a} from h)) hbm)
  · have h3 : m ≤ bᶜ := sInf_le (show bᶜ ∈ {a | f a} from h)
    have hb : b ≤ bᶜ := hbm.le.trans h3
    exact hb0.ne' (le_compl_self.mp hb)

/-
  Une question laissée ouverte par Peirce, « Some Amazing Mazes », note de 1908 (PMSW 214) :
  « Should further investigation prove that a second-abnumeral multitude can in no way be
  linearly arranged, my former opinion […] will need modification. »
  https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=259&passage=Should%20further%20investigation%20prove%20that%20a%20second-abnumeral%20multitude%20can%20in%20no%20way%20be%20linearly%20arranged%2C%20my%20former%20opinion%20that
  La « seconde multitude abnumérable » est celle des ensembles d'ensembles d'entiers.
  Peut-elle être rangée en série linéaire ? Avec l'axiome du choix, que Mathlib suppose, oui (Zermelo 1904).
  Sans l'axiome du choix, la question est d'une autre nature (hors d'atteinte ici).
-/
theorem seconde_abnumerable_ordonnable : Nonempty (LinearOrder (Set (Set ℕ))) := by
  classical
  exact ⟨linearOrderOfSTO WellOrderingRel⟩
