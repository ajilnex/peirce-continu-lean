# E022 — Ce qui est possible un à un l'est-il ensemble ?

## Question
En 1898, Peirce fait dépendre l'existence de ce que tout ce qui est possible ne l'est pas ensemble. En janvier 1904, il cherche où passe la limite. Il la place à la multitude des nombres entiers. A-t-il raison ?

## Statut
Statut : ouverte — confiance : moyenne

## Textes
- [NEM 4:135](https://rayons.kenoseme.fr/lire/Peirce1976New?page=165&passage=individual%20existence%20depends%20upon%20the%20circumstance%20that%20not%20all%20that%20is%20possible%20is%20possible%20in%20conjunction) (manuscrit 942) : « individual existence depends upon the circumstance that not all that is possible is possible in conjunction ».
- [NEM 3:900](https://rayons.kenoseme.fr/lire/Peirce1976NewIII-b?page=142&passage=The%20principle%20that%20if%20each%20one%20of%20a%20class%20of%20propositions%20is%20possible%20in%20every%20possible%20determination%20of%20the%20others%20in%20respect%20to%20truth%20and%20falsity%2C%20all%20are%20possible%20simultaneously%2C%20holds%20for%20classes%20of%20existent%20and%20destined%20facts) (lettre à E. H. Moore, 2 janvier 1904) : « The principle that if each one of a class of propositions is possible in every possible determination of the others in respect to truth and falsity, all are possible simultaneously, holds for classes of existent and destined facts ».
- [NEM 3:900](https://rayons.kenoseme.fr/lire/Peirce1976NewIII-b?page=142&passage=it%20does%20not%20hold%20for%20the%20possibilities%20of%20possibilities%20of%20which%20an%20ultranumerable%20collection%20must%20be%20composed) : « but it does not hold for the possibilities of possibilities of which an ultranumerable collection must be composed; and therefore my proposed demonstration is fallacious ».
- [NEM 3:919](https://rayons.kenoseme.fr/lire/Peirce1976NewIII-b?page=161&passage=a%20collection%20greater%20than%20the%20collection%20of%20all%20whole%20numbers) (brouillon du même texte) : une collection *ultranumerable* est « a collection greater than the collection of all whole numbers ».

## Littérature secondaire
- Nous n'avons trouvé aucun commentaire de ce principe. La démonstration que Peirce retire portait sur la comparaison de deux collections ([NEM 3:919](https://rayons.kenoseme.fr/lire/Peirce1976NewIII-b?page=161&passage=I%20can%20prove%20the%20proposition%20that%20two%20collections%20cannot%20be%20greater%20than%20one%20another%20in%20various%20ways)). C'est la question d'[E005](E005-trichotomie-et-bon-ordre.md).
- **Les mathématiciens.** Combien de demandes faites à un point de la ligne se satisfont-elles ensemble ? Toujours une multitude dénombrable, d'après un théorème de Baire. Au-delà, et tant qu'on ne les prend pas toutes, les axiomes ordinaires ne tranchent pas ([diagramme de Cichoń](https://en.wikipedia.org/wiki/Cicho%C5%84%27s_diagram)).

## Raisonnement
1. **Le principe.** Une classe de propositions est donnée. Certains cas sont possibles. Quel que soit le cas possible, chaque proposition le reste quand on l'y ajoute. Toutes peuvent-elles alors être vraies à la fois ?
2. **Sans rien supposer d'autre, il ne vaut que des classes finies** (`fini_seulement`). Supposons qu'une suite sans fin de tirages ne donne pile qu'un nombre fini de fois. À chaque tirage, pile est possible, quels que soient les autres. Pile à tous les tirages ne l'est pas. La limite de Peirce est donc trop haute, si l'on n'ajoute rien.
3. **Une condition la rend juste.** Disons que le possible *passe à la limite des suites* quand une suite sans fin d'étapes possibles compose quelque chose de possible. Alors le principe vaut des classes dénombrables, et d'elles seules (`denombrable_seulement`). C'est la limite que Peirce indique.
4. **Cette condition convient à ce qu'il en dit.** Le principe vaudrait des faits « existent and destined ». Des faits qui arrivent l'un après l'autre forment une suite, et ce qui est destiné est ce que la suite atteint sans jamais s'arrêter. Cette lecture est la nôtre.
5. **Si le possible passe à la limite de toute chaîne, le principe vaut toujours** (`toujours`). La preuve emploie l'axiome du choix. Or la comparaison des collections, que Peirce voulait démontrer, équivaut à cet axiome (E005). Il a donc vu où sa démonstration demandait plus que ce qu'on lui accorderait.
6. **La même limite sur la ligne.** Demandons à un point d'être autre que a. C'est toujours encore possible, quel que soit l'intervalle où on l'a situé. Une multitude dénombrable de demandes de cette sorte se satisfont ensemble (`demandes_denombrables`). Toutes ne le peuvent pas (`jamais_toutes`).

## Ce que ce modèle ne dit pas
- Une possibilité n'y est qu'un cas admis dans une liste. Peirce parle de *possibilities of possibilities*, et ce second étage manque ici.
- Le principe peut valoir d'une collection plus grande dans tel cas particulier. On montre seulement qu'il n'y vaut plus toujours.

## Conclusion
Peirce a raison, à une condition qu'il ne dit pas : que le possible passe à la limite des suites, et de rien de plus. La phrase de 1898 prend alors un sens précis. Des possibles peuvent s'accorder deux à deux, et même en suite sans fin, sans s'accorder tous.

La multitude retrouve ici un rôle. Ce n'est pas elle qui retire aux points leur identité ([E012](E012-cohesion.md)). Mais elle dit jusqu'où ce qui est possible un à un l'est ensemble.

## Preuves Lean
- `PeirceLean/Cadres/PossiblesEnsemble.lean` : `fini_seulement`
- `PeirceLean/Cadres/PossiblesEnsemble.lean` : `denombrable_seulement`
- `PeirceLean/Cadres/PossiblesEnsemble.lean` : `toujours`
- `PeirceLean/Cadres/PossiblesEnsemble.lean` : `demandes_denombrables`
- `PeirceLean/Cadres/PossiblesEnsemble.lean` : `jamais_toutes`

## Ce qui ferait réviser
- Un texte où Peirce dit ce qu'il entend par *possibilities of possibilities*. Il emploie aussi l'expression dans un manuscrit de géométrie que nous n'avons pas encore lu à cet endroit (NEM 2:519).
- Une autre lecture de *destined*.

## Historique
- 2026-12-24 : ouverture, en cherchant la date d'une autre lettre à Moore.
