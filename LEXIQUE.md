# Lexique

Les mots du dépôt, avec leur sens exact ici. Entre parenthèses, le mot de Peirce quand il y en a un. Entre accents graves, le nom de la définition dans Lean. Si notre sens s'écarte du sien, l'entrée le dit.

## Les collections et les multitudes

**Collection** (*collection*). Un tout fait d'individus. Vers 1897, Peirce emploie le mot même quand les individus sont soudés. En 1900, il le réserve aux individus distincts ([CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=383&passage=The%20explanation%20of%20their%20not%20forming%20a%20collection%20is%20that%20all%20the%20determinable%20points%20are%20not%20individuals%2C%20distinct%2C%20each%20from%20all%20the%20rest.)). Nous gardons l'usage large.

**Multitude** (*multitude*). La grandeur d'une collection d'individus distincts. Deux collections ont la même multitude si l'on peut apparier leurs individus un à un. Les mathématiciens disent *cardinal*.

**Dénombrable** (*denumeral*). La multitude des nombres entiers.

**Abnumérable** (*abnumeral*, *abnumerable*). Une multitude infinie qui n'est pas dénombrable. La **première** est celle des collections de nombres entiers, qui est aussi celle des nombres réels. La **seconde** est celle des collections de collections de nombres entiers, et ainsi de suite.

**Supermultitudineux** (*supermultitudinous*). Se dit d'une collection qui dépasse toute multitude. Peirce la définit ainsi dans le manuscrit 28 : elle n'a pas plus de façons d'être répartie en deux demeures qu'elle n'a d'individus. Pour nous, ces deux traits sont différents, et aucun n'entraîne l'autre ([E011](enquetes/E011-toujours-de-la-place.md), [E012](enquetes/E012-cohesion.md)).

**Répartition en deux demeures** (*distribution into two abodes*, `Repartition`). Une façon de placer chaque individu dans l'un de deux groupes, sans reste et sans partage. L'un des groupes peut être vide.

**Sous-collection possible** (`SousCollection`). Elle dit de chaque individu à quel degré il en fait partie. Elle doit respecter l'identité : ce qui vaut de a vaut de b, dans la mesure où a est b (`Respecte`). Quand les individus sont tous distincts, c'est une collection ordinaire de certains d'entre eux.

## La vérité

**Occasion.** Ce selon quoi un énoncé peut valoir ou non : un instant, un lieu, un état. Le mot est le nôtre. Dans nos modèles, les occasions forment une ligne, et cette ligne est encore celle de l'analyse. C'est un défaut connu ([programme](PROGRAMME.md), problème 2).

**Degré de vérité.** La partie des occasions où un énoncé vaut. **Vrai** : il vaut à toutes. **Faux** : il ne vaut à aucune. Entre les deux, il y a d'autres degrés. Un degré n'est pas une probabilité.

**Règle du voisinage.** Un énoncé ne vaut à une occasion que s'il vaut tout autour d'elle. Peirce la donne en 1892, vers 1900 et en 1909 ([E014](enquetes/E014-au-point-limite.md)).

**Refus d'un énoncé.** Son refus vaut à une occasion si l'énoncé ne vaut nulle part autour d'elle.

**Tiers exclu** (*principle of excluded middle*). « p ou non p » est vrai, quel que soit p. Il échoue quand un énoncé change : au point où il change, ni lui ni son refus ne vaut dans tout un voisinage.

**Algèbre de Heyting.** Une famille de degrés de vérité où l'on sait dire « et », « ou », « si » et « non », sans supposer le tiers exclu. Les parties ouvertes d'un espace en donnent l'exemple. Peirce n'a pas ce nom, qui vient d'un mathématicien des années 1930.

**Algèbre de Boole.** La même chose, avec le tiers exclu.

**Univers continu** (*continuous universe*, `UniversContinu`). Un univers dont on parle est continu si, de chacune de ses parties, on peut affirmer quelque chose qui n'y est ni entièrement vrai, ni entièrement faux. La définition est de 1896. Elle équivaut à la première règle de 1908 ([E001](enquetes/E001-continu-parfait-sans-points.md)).

**Nécessaire, possible.** Nécessaire : vrai à toutes les occasions. Possible : vrai à une occasion au moins. Ce sont nos définitions de travail, plus pauvres que la modalité de Peirce ([E008](enquetes/E008-possible-et-non-construit.md)).

**Général** (*general*). Ce pour quoi le tiers exclu ne vaut pas. Le triangle en général n'est ni isocèle ni scalène.

**Vague** (*vague*). Ce pour quoi le principe de contradiction ne vaut pas.

## L'identité

**Identité graduée** (`Identite`). Elle donne à chaque énoncé « a est b » un degré de vérité. Tout individu est pleinement lui-même. L'identité est symétrique, et transitive : a est c au moins dans la mesure où a est b et b est c.

**Identité partielle** (`IdentitePartielle`). La même chose, sans demander que tout individu soit pleinement lui-même. « a est a » a donc lui aussi un degré (`soi`). C'est la notion de Fourman et Scott. Elle rend mieux ce que Peirce dit des idées en 1896 ([E009](enquetes/E009-individus-sans-identite.md)).

**Distincts.** « a est b » est faux à toutes les occasions.

**Confondus en partie, ou immédiatement liés** (`Lies`). « a est b » n'est pas entièrement faux. C'est notre traduction à l'essai de *immediate connection* ([E010](enquetes/E010-mode-de-connexion.md)). Deux individus peuvent être à la fois non identiques et non distincts.

**Liés de proche en proche** (`DeProcheEnProche`). On passe de l'un à l'autre par une suite finie d'individus, chacun immédiatement lié au suivant.

**Point marqué** (*marked*). Un point dont la place est fixée par rapport aux autres points marqués : il est pleinement avant, ou pleinement après chacun d'eux. Deux points marqués sont distincts.

**Point général** (`point_general`). Un point y tel que « y est après a, ou avant b » est vrai, sans qu'aucun des deux membres le soit.

**Exactement semblables** (*exactly alike*, `Semblables`). Deux points sont exactement semblables si aucune des qualités qu'on admet ne les distingue. Tout dépend donc des qualités admises. Ils peuvent rester deux points ([E016](enquetes/E016-exactement-semblables.md)).

## La ligne

**Ligne de l'analyse.** La droite des nombres réels, telle que Cantor et Dedekind la définissent. Ses points sont tous distincts.

**Couper** (*sever*, `Indivisible`). Répartir tous les points en deux groupes non vides, sans reste et sans partage. Une ligne qu'on ne peut pas couper est dite **indivisible**, ou **cohésive**. C'est bien plus fort que d'être d'un seul tenant : la ligne de l'analyse se coupe.

**Couper librement** (`CoupureLibre`). Couper une ligne ordonnée sans qu'aucun des deux morceaux ait un bout à l'endroit de la coupure. La ligne de l'analyse se coupe, mais jamais librement : l'un des deux morceaux garde toujours un bout.

**Inséparable** (`Inseparable`). Se dit d'une collection dont aucune répartition ne sépare deux individus : ils vont tous du même côté, au même degré. Indivisible veut dire : inséparable, avec des degrés de vérité d'un seul tenant.

**D'un seul tenant.** Des degrés de vérité sont d'un seul tenant si l'on ne peut pas partager les occasions en deux parties ouvertes non vides, sans reste. Les mathématiciens disent *connexe*.

**Place** (*room*, `PlaceEntre`). Une ligne a toujours de la place si, entre deux groupes de points marqués, dont le premier est tout entier avant le second, il y a encore un point, si nombreux que soient ces points.

**Place en puissance** (`Agrandit`). La ligne donnée n'a pas toute la place demandée, mais elle s'agrandit en une ligne de même nature qui l'a.

**Semblable.** Deux lignes sont semblables s'il y a de l'une à l'autre une correspondance un à un qui conserve l'ordre, et l'identité avec ses degrés s'il y a lieu.

**Réflexif.** Se dit d'un tout dont chaque partie contient une partie semblable au tout. Le mot est de Zalamea ([Zalamea 2012, p. 16](https://rayons.kenoseme.fr/lire/Zalamea2012Peirce?page=29&passage=any%20of%20its%20parts%20possesses%20in%20turn%20another%20part%20similar%20to%20the%20whole)). Nous vérifions un trait plus fort : chaque partie est elle-même semblable au tout. Aucun des deux ne sépare Peirce de Cantor, si l'on ne compte pas les points pour des parties ([E011](enquetes/E011-toujours-de-la-place.md)).

**Homogène.** N'importe quel point prend la place de n'importe quel autre par une transformation qui conserve toutes les relations.

**Singularité topique** (*topical singularity*). Une place d'où l'on peut partir de moins de façons, ou de plus de façons, que des autres. Sur une ligne : un bout ou un embranchement.

**Mode de connexion** (*mode of connection*, `MemeMode`). La façon dont une partie tient au reste. Deux parties ont le même mode si une transformation continue et réversible du tout envoie l'une sur l'autre.

**Anneau** (*self-returning line*). Une ligne qui revient sur elle-même. Une seule marque ne la partage pas.

**Cyclose** (*cyclosis*). Pour une surface, un nombre qui compte les façons d'en faire le tour sans pouvoir se resserrer en un point. Dans [E019](enquetes/E019-lignes-fermees.md), c'est le nombre de lignes fermées qu'il faut pour composer toutes les autres. Elle vaut 0 pour la sphère et 1 pour le plan de la perspective ([CP 4.225](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=652&passage=The%20cyclosis%20of%20a%20spherical%20surface%20is%200%3B%20that%20of%20an%20unlimited%20plane%20is%201)).

**Anse** (*fornix*). Un pont qui relie deux endroits d'une surface. On peut la couper sans mettre la surface en deux morceaux ([NEM 2:177](https://rayons.kenoseme.fr/lire/Peirce1976NewII?page=211&passage=so%20as%20to%20produce%20two%20edges%2C%20without%20cutting%20the%20surface%20into%20two%20pieces)).

**Surface artiad, surface perissid** (`Artiade`). Sur une surface *artiad*, toute ligne fermée coupe ses voisines un nombre pair de fois ([NEM 2:178](https://rayons.kenoseme.fr/lire/Peirce1976NewII?page=212&passage=An%20artiad%20surface%20is%20a%20surface%20upon%20which%20two%20self-returning%20lines%20that%20do%20not%20make%20the%20circuit%20of%20fornices%20nor%20of%20singularities%20in%20different%20ways)). Sur une surface *perissid*, certaines les coupent un nombre impair de fois ([NEM 2:178](https://rayons.kenoseme.fr/lire/Peirce1976NewII?page=212&passage=A%20perissid%20surface%20is%20a%20surface%20upon%20which%20any%20two%20self-returning%20lines%20of%20a%20certain%20kind%20always%20have%20an%20odd%20number%20of%20points%20of%20intersection)). Dans l'espace de la perspective, une surface perissid n'a qu'un côté ([RLT 251](https://rayons.kenoseme.fr/lire/Peirce1992Reasoning?page=265&passage=or%20what%20comes%20to%20the%20same%20thing%2C%20it%20has%20only%20one%20side.)).

**Continu entier** (*entire continuum*). Un continu parfaitement uniforme, et qui revient sur lui-même ([NEM 2:260](https://rayons.kenoseme.fr/lire/Peirce1976NewII?page=294&passage=A%20continuum%20whose%20variability%20is%20perfectly%20uniform%20and%20returns%20into%20itself%20is%20called%20an%20entire%20continuum.)). Selon Peirce, le lieu en est un, et la couleur n'en est pas un.

## Les qualités

**Degré, maximum, contraire** (`Variation`). Le degré d'une qualité est son intensité. À zéro, toutes les qualités n'en font qu'une ([NEM 4:128](https://rayons.kenoseme.fr/lire/Peirce1976New?page=158&passage=A%20green%20with%20zero%20luminosity%20is%20the%20same%20as%20a%20red%20of%20zero%20luminosity)). La qualité contraire est celle qu'on trouve de l'autre côté du zéro ([NEM 4:130](https://rayons.kenoseme.fr/lire/Peirce1976New?page=160&passage=when%20a%20quality%20diminishes%20in%20intensity%20to%20zero%20it%20can%20then%20continue%20the%20same%20line%20of%20change)). Ce n'est pas la négation d'un énoncé.

**Dimension distincte** (d'un continu de qualités). Ce qui peut varier pendant que tout le reste demeure. Ce sens est le nôtre. Peirce dit qu'au-delà de toute multitude « there cease to be any distinct dimensions » ([RLT 254](https://rayons.kenoseme.fr/lire/Peirce1992Reasoning?page=268&passage=If%20the%20multitude%20of%20dimensions%20surpasses%20all%20discrete%20multitudes%20there%20cease%20to%20be%20any%20distinct%20dimensions.)). Il dit aussi que chaque qualité « makes a dimension of the continuum of quality » ([NEM 4:135](https://rayons.kenoseme.fr/lire/Peirce1976New?page=165&passage=Every%20such%20quality%20makes%20a%20dimension%20of%20the%20continuum%20of%20quality.)).

**Réunion positive** (`ReunionPositive`). Une réunion dit de chaque qualité si elle y entre. Elle est positive si sa réponse se reconnaît à un nombre fini de traits présents, et jamais à un trait qui manque ([E021](enquetes/E021-reunions-de-qualites.md)). Ce n'est pas le sens de *positive* chez Peirce.

**Passer à la limite des suites** (`PasseLesSuites`). Se dit du possible, quand une suite sans fin d'étapes possibles compose quelque chose de possible ([E022](enquetes/E022-possibles-ensemble.md)).

**Cube de Hilbert**. L'espace de toutes les suites sans fin de degrés pris entre −1 et 1. Il a une infinité de dimensions, et aucun de ses points n'est à part ([E020](enquetes/E020-qualites-contraires.md), étape 10).

## La loi prise en général

**Loi de relation** (*law of relationship*, `Loi`). Des relations, et une règle qui dit quels groupes de marques, munis de ces relations, sont admis. Toute partie d'un groupe admis est admise. Le mot est de Peirce, la définition est la nôtre ([E017](enquetes/E017-loi-de-relation-en-general.md)).

**Marque.** Un point déterminé. Marquer, c'est ajouter un individu dont on dit les relations avec ceux qui sont déjà marqués.

**Stade.** Un groupe de marques admis par la loi. On passe d'un stade à un autre en ajoutant des marques, sans rien changer aux relations des anciennes.

**Prise en général.** On considère tous les stades que la loi admet, sans en choisir un. Une qualité vaut alors d'une marque si elle vaut encore d'elle à tous les stades suivants. Les mathématiciens parlent de *modèle générique*.

**Loi inépuisable** (*no possible multitude of singulars is adequate to it*, `Inepuisable`). Quelle que soit une multitude, la loi admet autant de marques. Vers 1905, Peirce appelle cela la généralité de la ligne ([CP 5.530](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=388&passage=in%20that%20respect%20the%20line%20is%20truly%20general%3B%20no%20possible%20multitude%20of%20singulars%20is%20adequate%20to%20it.)). En mai 1908, il ne le demande plus ([PMSW 222](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=267&passage=there%20is%20room%20for%20a%20good%20many%20%28not%20necessarily%2C%20I%20think%2C%20even%20an%20infinite%20multitude%29)).

**Loi régulière** (*general rule*, *regularity*, `Reguliere`). La loi dit la même chose de deux groupes finis d'autant de marques : on peut porter l'un sur l'autre sans changer aucune relation. Peirce le dit vers 1894 des collections de points de l'espace ([NEM 2:255](https://rayons.kenoseme.fr/lire/Peirce1976NewII?page=289&passage=precisely%20like%20every%20equal%20and%20equally%20distinguishable%20collection)), et plus tard des parties d'un continu ([E018](enquetes/E018-regle-generale.md)). Les mathématiciens disent d'une telle relation qu'elle est *monomorphe*.

**Loi parfaite, ou sans exception** (*perfect*, `Parfaite`). La loi est régulière et, dans chaque groupe fini, on peut porter chaque marque à la place de chaque autre. En 1898, Peirce refuse le nom de *perfect continuum* à ce qui peut avoir un premier et un dernier ([RLT 250](https://rayons.kenoseme.fr/lire/Peirce1992Reasoning?page=264&passage=no%20perfect%20continuum%20can%20be%20defined%20by%20a%20dyadic%20relation.)). En 1902, *perfect generality* marque plutôt un degré, celui d'une généralité complète. En août 1905, la continuité du temps est « an exceptionless generality of relations » ([NEM 3:814](https://rayons.kenoseme.fr/lire/Peirce1976NewIII-b?page=56&passage=The%20continuity%20is%20an%20exceptionless%20generality%20of%20relations%2C%20especially%20involving%20the%20perfect%20non-metrical%20homogeneity%20of%20all%20its%20parts)).


## Les axiomes en jeu

**Axiome du choix.** Dans une famille de collections non vides, on peut choisir un individu de chacune, d'un seul coup. Il revient au même de dire que toute collection se range de façon que chacune de ses parties non vides ait un premier individu.

**Axiome de remplacement.** Si l'on associe un ensemble à chaque élément d'un ensemble, tous les ensembles obtenus forment à leur tour un ensemble. Il permet de dépasser l'échelle des multitudes de Peirce ([E006](enquetes/E006-echelle-des-multitudes.md)).

**Hypothèse du continu.** Il n'y a pas de multitude entre celle des entiers et celle des nombres réels. L'hypothèse **généralisée** dit la même chose à chaque degré de l'échelle. Les axiomes usuels ne permettent ni de les démontrer ni de les réfuter.

## La vérification

**Lean.** Un logiciel qui contrôle chaque pas d'une démonstration. **Mathlib** est la bibliothèque de mathématiques déjà vérifiées sur laquelle le dépôt s'appuie.

**Cadre.** Les règles de raisonnement et les objets de départ qu'on se donne. Celui de Mathlib admet le tiers exclu et le choix, et fait des espaces avec des ensembles de points. Un résultat peut dépendre du cadre ([E015](enquetes/E015-quel-cadre.md)).

**Sans aucun axiome.** Se dit d'une preuve qui n'emploie que les règles de base de Lean, sans tiers exclu ni choix. Elle vaut alors aussi en logique intuitionniste.

**Modèle.** Un exemple construit où des énoncés sont vrais. Il montre qu'ils ne se contredisent pas. Il ne montre pas que le monde est ainsi, ni que Peirce y pensait.
