# E016 — Des points exactement semblables, jusqu'à ce qu'on les marque

## Question
En 1900, Peirce écrit que les points non déterminés d'une ligne sont en eux-mêmes « all exactly alike », et qu'ils deviennent distincts quand on les détermine. Peut-on le dire sans changer de logique, sur une ligne faite de points ? Et le nombre des points y joue-t-il un rôle ?

## Statut
Statut : close — confiance : moyenne

## Textes
- [CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=383&passage=are%20mere%20potentialities%2C%20and%2C%20as%20such%2C%20cannot%20react%20upon%20one%20another%20actually%3B%20and%2C%20per%20se%2C%20they%20are%20all%20exactly%20alike) (1900) : les points non déterminés « are mere potentialities, and, as such, cannot react upon one another actually; and, per se, they are all exactly alike ».
- [CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=384&passage=any%20possible%20multitude%20of%20points%2C%20once%20determined%2C%20become%20so%20distinct%20by%20the%20act%20of%20determination.) : une multitude de points, une fois déterminée, devient distincte « by the act of determination ».
- [CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=383&passage=there%20are%20only%20so%20many%20points%20on%20the%20line%20as%20have%20been%20marked%2C%20or%20otherwise%20determined%2C%20upon%20it) : il n'y a sur la ligne que les points marqués, ou déterminés d'une autre façon.
- [CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=384&passage=Every%20point%20actually%20marked%20upon%20it%20breaks%20its%20continuity%2C%20in%20one%20sense.) : « Every point actually marked upon it breaks its continuity, in one sense. »
- [CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=384&passage=there%20is%20room%20for%20any%20multitude%20at%20every%20part%20of%20the%20line%2C%20makes%20it%20continuous.%20Every%20point%20actually%20marked%20upon%20it%20breaks%20its%20continuity%2C%20in%20one%20sense.) : c'est la place pour toute multitude, en toute partie de la ligne, qui la rend continue.
- [CP 4.198](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=631&passage=the%20units%20are%20or%20may%20be%20in%20all%20respects%20precisely%20alike%2C%20that%20is%2C%20have%20the%20same%20general%20characters%2C%20although%20they%20differ%20individually) (1897) : les unités d'une collection finie peuvent être « in all respects precisely alike » et différer pourtant comme individus.

## Littérature secondaire
- **Dipert (1997)** insiste sur l'exigence de Peirce : pour former une collection, des individus doivent pouvoir être distingués les uns des autres ([Houser et al. 1997, p. 64](https://rayons.kenoseme.fr/lire/Houser1997Studies?page=80&passage=These%20individuals%2C%20qua%20individuals%2C%20must%20be%20distinguishable%20from%20one%20another.)).
- **Havenel (2008)** date le changement : avant 1900, la ligne est une collection de points potentiels ; ensuite, une collection ne peut plus être continue ([Havenel 2008, p. 108](https://rayons.kenoseme.fr/lire/Havenel2008Peirce?page=24&passage=a%20collection%20is%20made%20of%20discrete%20elements%2C%20so%20that%20a%20collection%20can%20in%20no%20way%20be%20continuous.)).
- L'idée de définir une ressemblance par les transformations qui laissent quelque chose en place vient de Galois et de Klein. Nous n'avons trouvé aucun commentateur qui lise CP 3.568 ainsi. La recherche n'est pas complète : Moore, Myrvold, Johanson, Hudry et Vargas n'ont pas été relus pour cela.

## Raisonnement
1. **Exactement semblable, défini.** On prend une ligne faite de points, au sens usuel, et l'on y fait des marques. On n'admet d'une qualité que ceci : elle ne change pas quand on déforme la ligne sans changer l'ordre ni bouger les marques. Deux points sont exactement semblables si aucune qualité admise ne les distingue. On démontre que cela revient à dire : une déformation permise amène l'un sur l'autre (`semblables_ssi_deplacement`). Elle ne les échange pas. Si l'un vient avant l'autre, aucune déformation qui garde l'ordre ne peut les permuter.
2. **Avant toute marque.** Tous les points sont exactement semblables (`tous_semblables`), et on ne peut pas couper la ligne (`sans_marque_indivisible`).
3. **Avec un nombre fini de marques.** Un point marqué n'est semblable à aucun autre (`distinct_une_fois_marque`). La ligne se coupe en chaque marque (`marquer_rompt`), et nulle part ailleurs (`coupe_aux_marques`). Les seuls points qu'une qualité admise désigne sont les points marqués (`designe_ssi_marque`). C'est la lettre de trois phrases de 1900. Une quatrième, qu'il n'y a sur la ligne que les points marqués, n'est rendue qu'à moitié : les autres points existent, mais rien ne les désigne.
4. **Le nombre.** Tant qu'il n'y a qu'un nombre fini de marques, le nombre des points n'y change rien. Tout ce qui précède vaut déjà de la série des fractions, qui n'est que dénombrable. Avec une infinité de marques, il compte.
   - La ligne de l'analyse s'épuise : quand on marque les points rationnels, tous les points deviennent distincts (`reels_epuises`).
   - Une ligne plus grande ne s'épuise pas. Pour toute multitude, il y a une ligne dont aucun marquage de cette multitude ne distingue tous les points (`jamais_toutes_distinctes`).
   Cela soutient Peirce en 1900 : si la ligne est faite de points, elle doit en avoir assez pour qu'il en reste toujours d'indistincts.
5. **Ce que ce cadre ne rend pas.**
   - Les points y sont donnés d'avance, et deux points restent deux points. Peirce dit qu'il n'y a sur la ligne que les points marqués ([CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=383&passage=there%20are%20only%20so%20many%20points%20on%20the%20line%20as%20have%20been%20marked%2C%20or%20otherwise%20determined%2C%20upon%20it)), et que les autres ne sont pas des individus.
   - La ressemblance n'est qu'une des trois raisons qu'il donne. Elle ne suffit pas, puisque des unités peuvent être exactement semblables et différer ([CP 4.198](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=631&passage=the%20units%20are%20or%20may%20be%20in%20all%20respects%20precisely%20alike%2C%20that%20is%2C%20have%20the%20same%20general%20characters%2C%20although%20they%20differ%20individually)).
   - Couper au point marqué laisse la marque d'un seul côté. Chez Peirce, le point marqué devient deux points ([RLT 159](https://rayons.kenoseme.fr/lire/Peirce1992Reasoning?page=173&passage=where%20is%20that%20marked%20point%20now%3F%20It%20has%20become%20two%20points.)).

## Conclusion
Trois phrases de 1900 s'accordent entre elles et sont vraies d'une ligne ordinaire, à condition de n'admettre que les qualités qui ne nomment aucun point. Mais on n'y perd que les moyens de distinguer. On n'y perd pas la distinction. Pour ce que Peirce appelle une simple possibilité, il faut un cadre sans points donnés ([E017](E017-loi-de-relation-en-general.md)).

## Preuves Lean
- `PeirceLean/Cadres/Marques.lean` : `semblables_ssi_deplacement`
- `PeirceLean/Cadres/Marques.lean` : `avant_admise`
- `PeirceLean/Cadres/Marques.lean` : `marque_admise`
- `PeirceLean/Cadres/Marques.lean` : `distinct_une_fois_marque`
- `PeirceLean/Cadres/Marques.lean` : `sans_correspondance`
- `PeirceLean/Cadres/Marques.lean` : `semblables_sans_marque_entre`
- `PeirceLean/Cadres/Marques.lean` : `tous_semblables`
- `PeirceLean/Cadres/Marques.lean` : `sans_marque_indivisible`
- `PeirceLean/Cadres/Marques.lean` : `marquer_rompt`
- `PeirceLean/Cadres/Marques.lean` : `coupe_aux_marques`
- `PeirceLean/Cadres/Marques.lean` : `designe_ssi_marque`
- `PeirceLean/Cadres/Marques.lean` : `trop_de_points`
- `PeirceLean/Cadres/Marques.lean` : `reels_epuises`
- `PeirceLean/Cadres/Marques.lean` : `ligne_aussi_grande`
- `PeirceLean/Cadres/Marques.lean` : `jamais_toutes_distinctes`

## Ce qui ferait réviser
- Un texte où Peirce distinguerait « exactly alike » de « indiscernable par une qualité ».
- Un commentateur qui aurait déjà lu CP 3.568 par des transformations.

## Historique
- 2026-12-23 : ouverture et clôture. Première formulation corrigée : nous disions que la symétrie « échange » deux points, ce qui est faux sur une ligne ordonnée.
