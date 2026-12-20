/-
  Le continu parfait de 1908 et la topologie sans points.

  Texte. Addendum du 26 mai 1908 à « Some Amazing Mazes » (CP 4.642) : un continu
  parfait est caractérisé par la généralité absolue de deux règles,
  (1) toute partie a des parties ;
  (2) toute partie suffisamment petite a le même mode de connexion immédiate
      avec les autres que toute autre partie.
  Peirce ajoute que sa théorie n'exige pas qu'il y ait des points sur la ligne,
  ni même qu'il y en ait aucun (MS « Supplement », 24 mai 1908, Moore 2010, p. 222).

  Traduction retenue ici (une parmi d'autres, voir JOURNAL.md) : les parties d'un continu
  forment une algèbre de Boole complète (on peut réunir et intersecter des parties,
  prendre le complément). La règle (1) devient : l'algèbre n'a pas d'atome.
  Un « point » est ce qu'est un point en topologie sans points (locales) : un morphisme de
  cadres vers Prop, c'est-à-dire une manière cohérente de dire, pour chaque partie,
  si le point y est.

  Théorème : si toute partie a des parties, il n'y a aucun point.
  La règle (2) n'est pas utilisée : la seule règle (1) suffit à exclure les points.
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
  Une question laissée ouverte par Peirce (MS 1908, Moore 2010, p. 214) : une collection de la
  « seconde multitude abnumérable » (les ensembles d'ensembles d'entiers) peut-elle être
  rangée en série linéaire ? Avec l'axiome du choix, que Mathlib suppose, oui (Zermelo 1904).
  Sans l'axiome du choix, la question est d'une autre nature (hors d'atteinte ici).
-/
theorem seconde_abnumerable_ordonnable : Nonempty (LinearOrder (Set (Set ℕ))) := by
  classical
  exact ⟨linearOrderOfSTO WellOrderingRel⟩
