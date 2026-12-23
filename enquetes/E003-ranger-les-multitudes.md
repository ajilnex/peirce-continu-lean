# E003 — Les multitudes abnumérables peuvent-elles être rangées en série linéaire ?

## Question
Peirce doute qu'une « seconde multitude abnumérable » puisse être rangée linéairement. A-t-il raison de douter ? Et l'ordre des fractions suffit-il pour la première ?

## Statut
Statut : rouverte — confiance : moyenne

## Textes
- [PMSW 213](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=258&passage=of%20a%20first-abnumerable%20collection%20are%20capable%20of%20being%20ranged%20in%20a%20linear%20series%2C%20and%20of%20being%20so%20described%20that) : les membres d'une collection de la première multitude abnumérable peuvent être rangés en série linéaire.
- [PMSW 214](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=259&passage=Should%20further%20investigation%20prove%20that%20a%20second-abnumeral%20multitude%20can%20in%20no%20way%20be%20linearly%20arranged%2C%20my%20former%20opinion%20that) : « Should further investigation prove that a second-abnumeral multitude can in no way be linearly arranged… ».

- [CP 3.526](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=353&passage=Is%20it%2C%20or%20is%20it%20not%2C%20logically%20possible%20for%20two%20collections%20to%20be%20so%20multitudinous%20that%20neither%20can%20be%20put%20into%20a%20one-to-one%20correspondence%20with%20a%20part%20or%20the%20whole%20of%20the%20other%3F) (1897) : « Is it, or is it not, logically possible for two collections to be so multitudinous that neither can be put into a one-to-one correspondence with a part or the whole of the other? » La question de la comparabilité est encore ouverte pour Peirce à cette date.
- CP 4.177-179 (1897) : une tentative de réponse. Seul CP 4.178 a été lu pour l'instant.
- [CP 4.675](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1036&passage=that%20of%20ascertaining%20whether%20or%20not%20the%20singulars%20of%20every%20collection%2C%20however%20great%2C%20can%20be%20the%20subjects%20of%20a%20linear%20relation) (octobre-novembre 1907, [manuscrit 200](E004-hypothese-du-continu.md)) : savoir si les individus de toute collection peuvent être rangés par une relation linéaire est une recherche « of the greatest urgency for logic, for metaphysics, and for cosmogony ». Peirce connaît la série « well-ordered » de Cantor. Il en construit une autre à sa façon (CP 4.676 et suivants, à étudier).

## Littérature secondaire
- Moore ([PMSW 217 (note de Moore)](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=262&passage=on%2024%20May%201908%20Peirce%20abandoned%20the%20supermultitudinous%20conception%20of%20continuity)) relie ce doute à la trichotomie des cardinaux, qui équivaut à l'axiome du choix (voir E005).

## Raisonnement
1. **Le cas des fractions.** Un isomorphisme d'ordre entre ℚ et ℝ serait d'abord une bijection, ce que les cardinaux interdisent (ℵ₀ < 2^ℵ₀).
2. **Le cas de la seconde multitude.** Avec l'axiome du choix, tout ensemble est bien ordonnable (Zermelo 1904), donc en particulier totalement ordonnable. Cela vaut pour l'ensemble des ensembles d'ensembles d'entiers.
3. **Le prix d'un rangement.** On peut dire plus que « avec le choix, oui ». Prenons le cercle, et la collection de toutes ses parties : elle est de la seconde multitude abnumérable. Rangeons-la en ligne, de n'importe quelle façon. À partir de ce rangement, et sans aucun autre choix, on définit un ensemble de points du cercle qui n'a pas de longueur, pas même zéro : il est « non mesurable » (démontré). On procède ainsi : à chaque point x, on associe la partie du cercle formée des points qu'on atteint depuis x par une rotation d'angle rationnel ; on retient x si la partie associée à x vient avant la partie associée à son symétrique.
4. **Ce que cela apprend sur le doute de Peirce.** Aucune règle de rangement de la seconde multitude ne peut être simple : elle produirait du même coup un ensemble qu'aucune mesure ne peut atteindre. Le doute de Peirce porte donc sur quelque chose de réel. Le rangement existe si l'on admet l'axiome du choix, mais personne ne peut en exhiber un par une description qui ne donnerait que des ensembles mesurables.

## Conclusion
Avec le choix, un rangement existe. Mais tout rangement de la seconde multitude abnumérable donne un ensemble non mesurable, alors que la première se range par une règle explicite (la première différence, PMSW 213). Peirce a donc raison de séparer les deux cas. Sans le choix, on s'attend à ce que la seconde multitude puisse n'avoir aucun rangement : il suffit pour cela d'un univers où tous les ensembles de réels sont mesurables. **Non vérifié ici** (références à lire : Solovay 1970, Shelah 1984).

## Preuves Lean
- `PeirceLean/Multitudes/Cardinaux.lean` : `rationnels_non_isomorphes_aux_reels`
- `PeirceLean/Multitudes/SecondeAbnumerable.lean` : `seconde_abnumerable_ordonnable`
- `PeirceLean/Multitudes/SecondeAbnumerable.lean` : `rangement_non_mesurable`

## Ce qui ferait réviser
- Un résultat de ZF montrant que 𝒫(𝒫(ℕ)) n'est pas totalement ordonnable dans certains modèles. Cela donnerait raison au doute de Peirce sans le choix. Le théorème de l'étape 3 y mène, si la lecture de Solovay le confirme.
- La lecture complète de « Multitude and Number » (CP 4.170-226), où Peirce essaie lui-même de comparer les multitudes, et celle de CP 4.676-681, où il cherche une série bien ordonnée aussi nombreuse que possible.

## Historique
- 2026-12-19 et 2026-12-20 : démontré dans Lean.
- 2026-12-23 : rouverte. Le théorème sur les ensembles non mesurables montre que « levé par le choix » était une réponse trop courte : elle ne disait pas ce que coûte le rangement.
- 2026-12-23 : texte de l'automne 1907 ajouté (CP 4.675).
