/-
  Le continu parfait de 1908 et la topologie sans points.

  Peirce, addendum du 26 mai 1908 à « Some Amazing Mazes, Fourth Curiosity »,
  The Monist 18 (1908) (CP 4.642) :
  « That being the case, my notion of the essential character of a perfect continuum is
  the absolute generality with which two rules hold good, 1st, that every part has parts;
  and 2d, that every sufficiently small part has the same mode of immediate connection
  with others as every other has. »

  Peirce, « Supplement », manuscrit du 24 mai 1908 (Philosophy of Mathematics,
  éd. M. Moore, 2010, p. 222) :
  « my own theory nowise necessitates there being more, or upon there necessarily being
  any at all, although it does suppose that there is room for a good many »
  (il s'agit des points sur la ligne).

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
  Une question laissée ouverte par Peirce, « Some Amazing Mazes », note, 1907-1908
  (Philosophy of Mathematics, éd. M. Moore, 2010, p. 214) :
  « Should further investigation prove that a second-abnumeral multitude can in no way
  be linearly arranged, my former opinion that the common conception of a line implies
  that there is room upon it for any multitude of points whatsoever will need
  modification. »
  La « seconde multitude abnumérable » est celle des ensembles d'ensembles d'entiers.
  Peut-elle être rangée en série linéaire ? Avec l'axiome du choix, que Mathlib suppose, oui (Zermelo 1904).
  Sans l'axiome du choix, la question est d'une autre nature (hors d'atteinte ici).
-/
theorem seconde_abnumerable_ordonnable : Nonempty (LinearOrder (Set (Set ℕ))) := by
  classical
  exact ⟨linearOrderOfSTO WellOrderingRel⟩
