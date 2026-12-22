# E003 — Les multitudes abnumérables peuvent-elles être rangées en série linéaire ?

## Question
Peirce doute qu'une « seconde multitude abnumérable » puisse être rangée linéairement. A-t-il raison de douter ? Et l'ordre des fractions suffit-il pour la première ?

## Statut
Statut : close — confiance : forte

## Textes
- [PMSW 213](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=258&passage=of%20a%20first-abnumerable%20collection%20are%20capable%20of%20being%20ranged%20in%20a%20linear%20series%2C%20and%20of%20being%20so%20described%20that) : les membres d'une collection de la première multitude abnumérable peuvent être rangés en série linéaire.
- [PMSW 214](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=259&passage=Should%20further%20investigation%20prove%20that%20a%20second-abnumeral%20multitude%20can%20in%20no%20way%20be%20linearly%20arranged%2C%20my%20former%20opinion%20that) : « Should further investigation prove that a second-abnumeral multitude can in no way be linearly arranged… ».

## Littérature secondaire
- Moore ([PMSW 217 (note de Moore)](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=262&passage=on%2024%20May%201908%20Peirce%20abandoned%20the%20supermultitudinous%20conception%20of%20continuity)) relie ce doute à la trichotomie des cardinaux, qui équivaut à l'axiome du choix (voir E005).

## Raisonnement
1. **Le cas des fractions.** Un isomorphisme d'ordre entre ℚ et ℝ serait d'abord une bijection, ce que les cardinaux interdisent (ℵ₀ < 2^ℵ₀).
2. **Le cas de la seconde multitude.** Avec l'axiome du choix, tout ensemble est bien ordonnable (Zermelo 1904), donc en particulier totalement ordonnable. Cela vaut pour l'ensemble des ensembles d'ensembles d'entiers.

## Conclusion
Avec le choix, le doute de Peirce est levé. Sans le choix, la question reste ouverte ici : il est cohérent avec ZF qu'il n'existe aucun ordre linéaire sur certains ensembles, mais nous ne l'avons pas vérifié pour celui-ci.

## Preuves Lean
- `PeirceLean/Multitudes/Cardinaux.lean` : `rationnels_non_isomorphes_aux_reels`
- `PeirceLean/Multitudes/SecondeAbnumerable.lean` : `seconde_abnumerable_ordonnable`

## Ce qui ferait réviser
- Un résultat de ZF montrant que 𝒫(𝒫(ℕ)) n'est pas totalement ordonnable dans certains modèles. Cela donnerait raison au doute de Peirce sans le choix. À chercher (modèles de Cohen, de Feferman).

## Historique
- 2026-12-19 et 2026-12-20 : démontré dans Lean.
