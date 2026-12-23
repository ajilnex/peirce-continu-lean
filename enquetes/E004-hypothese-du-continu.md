# E004 — Peirce a-t-il raison d'affirmer l'hypothèse du continu ?

## Question
Peirce écrit que la multitude des irrationnels est, à une près, la plus petite des multitudes infinies. Est-ce vrai ?

## Statut
Statut : close — confiance : forte

## Textes
- [PMSW 218](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=263&passage=irrational%20values%2C%20which%20is%2C%20excepting%20one%2C%20the%20smallest%20of%20all%20infinite%20multitudes%2C%20while%20there%20is%20a%20denumeral%20multitude%20of%20distinctly).

## Littérature secondaire
- Myrvold : Peirce n'a pas su démontrer l'hypothèse du continu généralisée et l'a le plus souvent simplement supposée ([Myrvold 1995, p. 515](https://rayons.kenoseme.fr/lire/Myrvold1995Peirce?page=9&passage=Unable%20to%20prove%20the%20truth%20of%20the%20generalized%20continuum%20hypothesis%2C%20Peirce%20for%20the%20most%20part%20simply%20assumed%20it%20to%20be%20true)). Il cite une tentative de preuve (NEM 3:84), dont Myrvold montre qu'elle prouverait aussi une fausseté.

## Raisonnement
L'énoncé est 2^ℵ₀ = ℵ₁. Il est cohérent avec ZFC : il est vrai dans l'univers constructible (Gödel 1938). Sa négation est aussi cohérente avec ZFC : on la force (Cohen 1963).

## Conclusion
L'énoncé est indépendant de ZFC. Peirce l'affirme comme un acquis, alors que ce n'est ni une vérité démontrable ni une erreur réfutable dans les axiomes usuels. Son argument de NEM 3:84 est fautif (Myrvold).

## Preuves Lean
Aucune dans ce dépôt. L'indépendance est vérifiée en Lean 3 par le projet Flypitch (Han et van Doorn, 2019). Mathlib ne permet de démontrer ni l'énoncé ni sa négation.

## Ce qui ferait réviser
- L'adoption d'un nouvel axiome qui trancherait (programme de Woodin ; les axiomes de forcing donnent 2^ℵ₀ = ℵ₂).

## Historique
- 2026-12-20 : close. Un cours a été envoyé à Aubin par courriel.
- 2026-12-23 : référence à Myrvold corrigée ; les numéros de page donnés dans les liens étaient ceux du fichier, non ceux du livre imprimé.
