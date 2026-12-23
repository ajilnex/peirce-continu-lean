# E007 — Le modèle de Vargas réalise-t-il la réflexivité du continu de Peirce ?

## Question
Francisco Vargas propose un modèle du continu de Peirce dans ZFC, qu'il tient pour « complet ». Son théorème principal dit que chaque monade est isomorphe au tout. Est-ce vrai ? Quelle est la portée de ce qu'il prouve ? Et qu'est-ce que cela réalise des exigences de Peirce ?

## Statut
Statut : ouverte — confiance : moyenne

## Textes
- MS S-14 et MS 718, cités par [Vargas, in Zalamea 2022, fichier p. 43](https://rayons.kenoseme.fr/lire/Zalamea2022Advances?page=43&passage=We%20have%20a%20series%20of%20series%20of%20series%2C%20ad%20infinitum.%20Every%20part%2C%20however%20closely%20designated%2C%20is%20still%20a%20series%20and%20divisible%20into%20further%20series) : « We have a series of series of series, ad infinitum. Every part, however closely designated, is still a series and divisible into further series. »
- [CP 4.642](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1005&passage=parts%3B%20and%20second%2C%20that%20every%20sufficiently%20small%20part%20has%20the%20same%20mode%20of%20immediate%20connection%20with%20others%20as%20every%20other) : règle (2), « every sufficiently small part has the same mode of immediate connection with others as every other has ».

## Littérature secondaire
- **Vargas.** Construction : [Vargas, in Zalamea 2022, fichier p. 44](https://rayons.kenoseme.fr/lire/Zalamea2022Advances?page=44&passage=For%20%CE%B1%20%E2%88%88%20Ord%20%E2%88%96%20%7B0%7D%20let%20%E2%9F%A8%F0%9D%92%9E%CE%B1%2C%20%3C%CE%B1%E2%9F%A9%20be%20defined%20as%20the%20set%20of%20%CE%B1-real%20sequences%20with%20the%20lexicographical%20order). Théorème 2.1 (une monade est isomorphe au tout) et sa preuve : [Vargas, in Zalamea 2022, fichier p. 45](https://rayons.kenoseme.fr/lire/Zalamea2022Advances?page=45&passage=The%20isomorphism%20follows%20because%20any%20sequence%20of%20ordinals%20cofinal%20in%20Ord%20is%20order-isomorphic%20to%20this%20class). Il démontre aussi que les « glissements » sont des automorphismes (théorème 2.2), et qu'une structure méréologique satisfait les axiomes de Whitehead selon Gerla (théorème 2.3).
- **Zalamea.** Pour lui, le modèle met fin aux controverses ([Zalamea 2018, p. 85](https://rayons.kenoseme.fr/lire/Zalamea2018Two?page=9&passage=Vargas%27%20model%20ends%2C%20once%20and%20for%20all%2C%20with%20the%20many%20fantastic%20speculations%20and%20controversies%20around%20Peirce%27s%20continuum)). Il écrit ailleurs qu'il n'y a plus aucun point dans ce modèle, mais seulement des parties étendues ([Waal 2024, p. 306](https://rayons.kenoseme.fr/lire/Waal2024Oxford?page=343&passage=There%20are%20no%20more%20points%20whatsoever%2C%20only%20extended%20parts%2C%20and%20a%20continuous%20weldedness)). Il résume la réflexivité par la formule que toute partie non vide est semblable au tout ([Zalamea 2018, p. 78](https://rayons.kenoseme.fr/lire/Zalamea2018Two?page=2&passage=that%20any%20nonvoid%20part%20is%20similar%20to%20the%20whole%20%28reflexivity%29)).

- **Vargas et Moore**, chapitre de 2021 dans l'*Histoire des continus* de Shapiro et Hellman. Vargas y reprend son modèle et répond à deux objections. Si l'on partait de ℚ au lieu de ℝ, la ligne obtenue se couperait ([Shapiro 2021, fichier p. 350](https://rayons.kenoseme.fr/lire/Shapiro2021History?page=350&passage=in%20the%20construction%20instead%20of%20%E2%84%9D%2C%20we%20obtain%20the%20same%20basic%20properties)) ; et les points potentiels s'y comprennent comme fondus les uns dans les autres, puisqu'il n'y a que des parties ([Shapiro 2021, fichier p. 350](https://rayons.kenoseme.fr/lire/Shapiro2021History?page=350&passage=only%20extended%20parts%2C%20so%20we%20can%20interpret%20this%20as%20saying%20that%20the%20potential%20points)).
- **Un précurseur à vérifier.** Zalamea attribue à Myrvold (1995) un modèle supermultitudinaire plus ancien, qui ajoute déjà des longueurs ordinales quelconques ([Zalamea 2012, p. 43](https://rayons.kenoseme.fr/lire/Zalamea2012Peirce?page=56&passage=A%20further%20supermultitudinous%20model%20for%20the%20continuum%2C%20adjoining%20arbitrary%20ordinal%20lengths)). Non vérifié dans Myrvold.

## Raisonnement
1. **Définitions (Vargas).**
   - Un lieu est une suite de réels de longueur ordinale α ≥ 1.
   - x <_Ord y : comparaison lexicographique jusqu'à la plus courte des deux longueurs.
   - y E x : y prolonge strictement x.
   - La monade M_x est l'ensemble des lieux y tels que y E x.
2. **Ce que Lean vérifie, à profondeur finie** (listes non vides, pour un ordre linéaire quelconque) :
   - l'ordre est strict : irréflexif et transitif ;
   - il n'est pas total : un lieu et un lieu qui le prolonge sont incomparables ;
   - tout lieu a des lieux en lui, ce qui est la règle (1) ;
   - chaque monade est isomorphe au tout, pour < et pour E, par y ↦ y privé de son début x ;
   - deux monades quelconques sont isomorphes.
   Ce modèle à profondeur finie est une traduction directe du passage du MS S-14 cité plus haut. Ce n'est pas la seule possible : le passage cité ne dit pas que chaque série est rangée comme ℝ.
3. **La vraie raison de la réflexivité, vérifiée aux longueurs ordinales.** Vargas invoque la cofinalité. Ce qui sert réellement, c'est l'addition à gauche : β ↦ α + β envoie les longueurs possibles sur les longueurs plus grandes que α, en respectant l'ordre, et γ ↦ γ − α la défait. Lean le confirme, avec des suites de longueur ordinale quelconque :
   - **Sans borne** (le 𝒞_Ord de Vargas) : chaque monade est isomorphe au tout, pour < et pour E, et deux monades quelconques sont isomorphes. C'est le théorème 2.1 et le corollaire 2.1 de Vargas.
   - **Supermultitude** : les lieux ne tiennent dans aucun ensemble. Dans Lean, ils forment un type d'un univers supérieur, et ils ne sont en bijection avec aucun type de l'univers des ensembles. C'est la « classe propre » de Vargas.
   - **Avec une borne b** (le modèle 𝒞_{<b}) : si b est clos par addition (additivement indécomposable : ω, ω², ω^ω…), la réflexivité vaut pour tout lieu.
   - **Réciproque, cas successeur** : si b = μ + 1, un lieu de longueur μ a une monade vide alors que le tout ne l'est pas. La réflexivité échoue.
   - **Réciproque, cas général : démontrée.** Le modèle borné par b est réflexif si et seulement si b est clos par addition, c'est-à-dire si b = 0 ou si b est une puissance de ω. Avec b = ω·2, par exemple, la réflexivité échoue. La raison est qu'un isomorphisme qui respecte E conserve la longueur des lieux : elle se lit dans la suite des lieux qui les contiennent. Vargas signale le cas où la borne est un cardinal (chapitre de 2021, remarque 1.7) ; le théorème donne toutes les bornes qui conviennent.
4. **Monades ou parties quelconques ?** Vargas prouve l'isomorphisme pour les monades. La formule de Zalamea, « toute partie non vide », dit plus. Contre-exemple probable : la réunion de deux monades disjointes. Ses lieux maximaux forment deux copies de ℝ mises bout à bout, ordre qui a un trou entre les deux copies et n'est donc pas isomorphe à ℝ. Esquisse, à formaliser.
5. **Tiers exclu (Vargas, section 2.4, [Vargas, in Zalamea 2022, fichier p. 49](https://rayons.kenoseme.fr/lire/Zalamea2022Advances?page=49&passage=We%20have%2C%20though%2C%20also%20statements%20in%20plain%20first%20order%20logic%20for%20which%20the%20principle%20of%20the%20excluded%20middle%20fails)).** Vargas dit que le tiers exclu échoue dans son modèle de Kripke. Mais dans un modèle de Kripke modal, chaque monde est classique : φ ou non-φ y est vrai. Ce qui échoue, c'est que φ soit vrai partout ou faux partout. C'est une bivalence de la validité globale, pas le tiers exclu, et cela diffère de l'échec heytingien de E002.
6. **Des individus distincts.** Pour Peirce, dans une collection supermultitudinaire, les individus « are no longer distinct from one another » ([NEM 3:87](https://rayons.kenoseme.fr/lire/Peirce1976NewIII?page=129&passage=collection%20is%20so%20great%20that%20its%20individuals%20are%20no%20longer%20distinct%20from%20one%20another.), cité par Vargas). Dans le modèle, chaque lieu reste un individu parfaitement distinct : deux lieux sont égaux ou différents, sans reste. La supermultitude est réalisée (point 3), mais pas la fusion des individus qui, selon Peirce, l'accompagne. Ce n'est pas un défaut de taille : aucun modèle à identité classique ne peut la réaliser. Vargas répond qu'il n'y a dans son modèle que des parties, et pas de points : c'est un autre sens de « ne pas être distincts ». [E009](E009-individus-sans-identite.md) sépare ces sens.
7. **Rapport à la règle (2).** L'homogénéité des monades rejoint l'idée d'un même mode pour toutes les petites parties. Mais le modèle n'a ni topologie ni relation de connexion immédiate entre parties voisines. La « connexion immédiate » de Peirce n'y est donc pas représentée. Voir [E010](E010-mode-de-connexion.md).
8. **La ligne de Vargas se coupe-t-elle ?** Peirce demande qu'on ne puisse pas séparer un continu en écartant ses points ([NEM 3:95](https://rayons.kenoseme.fr/lire/Peirce1976NewIII?page=137&passage=It%20is%20impossible%20to%20sever%20a%20continuum%20by%20separating%20the%20connections%20of%20the%20points%2C%20for%20the%20points%20only%20exist%20by%20virtue%20of%20those%20connections.%20The%20only%20way%20to%20sever%20a%20continuum%20is%20to%20burst%20it%2C%20that%20is%2C%20to%20convert%20that%20which%20was%20one%20into%20two.)). On cherche donc à partager les lieux en deux groupes, le premier tout entier avant le second, sans dernier lieu d'un côté ni premier lieu de l'autre.
   - **À toutes les longueurs ensemble**, c'est possible si et seulement si la ligne R dont on part se coupe ainsi. Avec ℝ, jamais ; avec ℚ, oui. La remarque de Vargas est donc juste, et démontrée.
   - **À longueur fixée**, supérieure à 1, la ligne se coupe librement en tout réel r, même construite sur ℝ. On met d'un côté ce qui est dans les lieux jusqu'à r, de l'autre ce qui est dans les lieux après r.
   - **Conséquence.** Ce qui empêche la coupure n'est pas l'accumulation des lieux longs. C'est la présence des lieux courts, qui les contiennent et qu'il faudrait entamer.
9. **La place entre les lieux.** Peirce demande aussi qu'il y ait de la place entre une suite et sa limite ([NEM 3:94](https://rayons.kenoseme.fr/lire/Peirce1976NewIII?page=136&passage=there%20is%20nothing%20in%20the%20nature%20of%20numbers%20to%20forbid%20the%20interpolation%20of%20any%20multitude%20of%20quantities%20between%20all%20the%20approximations%20of%20a%20convergent%20series%20and%20its%20limit.)). L'ordre de Vargas ne la donne pas : entre le lieu 0 et les lieux 1, 1/2, 1/3…, il n'y a aucun lieu (démontré). En revanche, il y a toute la place voulue à l'intérieur d'un lieu : un lieu peut éclater en autant de lieux qu'on veut. Voir [E011](E011-toujours-de-la-place.md).

## Conclusion
Provisoirement :
- Le théorème central de Vargas est juste. Il est vérifié dans Lean à profondeur finie, puis aux longueurs ordinales quelconques, avec la supermultitude.
- Sa justification doit être précisée : c'est la clôture par addition des longueurs qui fait la réflexivité. Un modèle borné par b est réflexif si et seulement si b est 0 ou une puissance de ω (point 3).
- Sa portée est plus étroite que les résumés de Zalamea : elle vaut pour les monades, non pour toute partie, et le tiers exclu n'est pas vraiment en défaut.
- Le modèle réalise la règle (1), une homogénéité et la supermultitude. Il ne réalise ni la fusion des individus au sens de l'identité graduée (point 6), ni la connexion immédiate de la règle (2) (point 7), ni la place entre une suite et sa limite (point 9).
- Il ne se coupe pas, mais seulement grâce aux lieux courts : à longueur fixée supérieure à 1, il se coupe partout (point 8).

## Preuves Lean
- `PeirceLean/Vargas/Fini.lean` : `lt_irrefl'`
- `PeirceLean/Vargas/Fini.lean` : `lt_trans'`
- `PeirceLean/Vargas/Fini.lean` : `lieux_emboites_incomparables`
- `PeirceLean/Vargas/Fini.lean` : `toute_partie_a_des_parties`
- `PeirceLean/Vargas/Fini.lean` : `reflexivite`
- `PeirceLean/Vargas/Fini.lean` : `homogeneite`
- `PeirceLean/Vargas/Ordinal.lean` : `reflexivite`
- `PeirceLean/Vargas/Ordinal.lean` : `homogeneite`
- `PeirceLean/Vargas/Ordinal.lean` : `supermultitude`
- `PeirceLean/Vargas/Ordinal.lean` : `reflexivite_bornee`
- `PeirceLean/Vargas/Ordinal.lean` : `non_reflexif_successeur`
- `PeirceLean/Vargas/Borne.lean` : `reflexif_ssi_clos`
- `PeirceLean/Vargas/Borne.lean` : `reflexif_ssi_puissance`
- `PeirceLean/Vargas/Borne.lean` : `non_reflexif_omega_deux`
- `PeirceLean/Vargas/Coupure.lean` : `partage_libre_iff`
- `PeirceLean/Vargas/Coupure.lean` : `lieux_reels_sans_partage_libre`
- `PeirceLean/Vargas/Coupure.lean` : `lieux_rationnels_se_partagent`
- `PeirceLean/Vargas/Coupure.lean` : `longueur_fixe_se_coupe`
- `PeirceLean/Vargas/Explosion.lean` : `explosion`
- `PeirceLean/Vargas/Explosion.lean` : `pas_de_place_entre`

## Ce qui ferait réviser
- Lire le chapitre complet de Vargas de 2022 (sections 2.5-2.9) : il y définit peut-être une connexion entre lieux voisins, qui réaliserait la règle (2).
- Une preuve dans Lean, ou une réfutation, du contre-exemple du point 4.

## Pistes
1. Formaliser le contre-exemple du point 4, après avoir relu ce que Zalamea entend par « partie ».
2. Formaliser les glissements (théorème 2.2).
3. Chercher dans le modèle une notion de voisinage, pour mettre à l'épreuve la règle (2).

## Historique
- 2026-12-20 : ouverte. Problème choisi parmi la littérature secondaire mathématique, parce que c'est le seul modèle qui prétend réaliser à la fois la règle (1), l'homogénéité et la supermultitude. Le cœur est vérifié dans Lean à profondeur finie.
- 2026-12-20 : version ordinale vérifiée dans Lean (théorème 2.1, corollaire 2.1, supermultitude, cas borné indécomposable, échec au successeur). Ajout du point 6 sur la distinction des individus.
- 2026-12-20 : le point 6 est repris et approfondi dans E009 (identité graduée).
- 2026-12-23 : réciproque démontrée pour toutes les bornes (point 3). Points 8 et 9 ajoutés : coupure de la ligne, place entre les lieux. Chapitre de Vargas et Moore (2021) lu. « Exactement » retiré du point 2, qui disait plus que la preuve. Pages corrigées : les numéros de page donnés dans les liens étaient ceux du fichier, non ceux du livre imprimé.
