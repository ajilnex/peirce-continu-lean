# E005 — La comparabilité des multitudes entraîne-t-elle le bon ordre ? Et qui l'a prouvée ?

## Question
Peirce dit que la comparabilité de deux collections quelconques (trichotomie) permet de ranger leurs unités en série linéaire. Il l'attribue à une preuve de Borel. Ces deux affirmations sont-elles justes ?

## Statut
Statut : close — confiance : forte

## Textes
- [CP 3.550](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=364&passage=we%20obtain%20the%20entire%20scale%20of%20collectional%20quantity%2C%20which%20we%20find%20to%20consist%20of%20two%20equal%20parts) (1897) : Peirce y suppose déjà « the previously proved proposition » de la comparabilité, et en tire l'arrangement linéaire.
- PMSW 218-219 (1908) : il regrette de n'avoir pu se procurer la preuve de Borel.
- [CP 4.675](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1036&passage=Students%20generally%20are%20either%20doubtful%20of%20his%20success%20or%20even%20deny%20it.) (octobre-novembre 1907) : Peirce définit correctement la série « well-ordered » de Cantor, puis rapporte que la plupart doutent de son succès ou le nient. Il ne mentionne pas le théorème de Zermelo (1904).

## Littérature secondaire
- Moore ([PMSW 218 (note de Moore)](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=263&passage=Peirce%20is%20operating%20under%20a%20misunderstanding%20here)) : Borel était sceptique sur la trichotomie et opposé au choix. Peirce pense sans doute au théorème de Cantor-Bernstein, publié par Borel en 1898.

## Raisonnement
Hartogs (1915) a montré que la trichotomie des cardinaux entraîne le bon ordre, donc l'axiome du choix.

## Conclusion
- L'implication affirmée par Peirce est **vraie**. Elle n'a été démontrée qu'en 1915, par Hartogs.
- L'attribution à Borel est une **méprise**.

## Preuves Lean
Aucune. Mathlib suppose déjà le choix, si bien que la trichotomie y est immédiate. Formaliser Hartogs demanderait un cadre sans choix.

## Ce qui ferait réviser
- Un texte de Peirce où il démontre lui-même l'implication. Il faudrait alors réévaluer sa priorité sur Hartogs.

## Historique
- 2026-12-20 : close.
- 2026-12-23 : retiré « peu de gens la connaissaient en 1908 », que rien n'appuyait.
- 2026-12-23 : texte de l'automne 1907 ajouté (CP 4.675).
