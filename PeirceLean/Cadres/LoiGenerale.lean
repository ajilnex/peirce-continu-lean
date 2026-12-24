import Mathlib

/-!
  Une loi de relation, prise en général. Enquête E017.

  Peirce, 1902 (CP 6.172) : « Continuity is nothing but perfect generality of a law of
  relationship. » Et 1900 (CP 3.568) : des individus ne peuvent être distincts que de trois façons,
  par réaction, par des qualités qu'ils ont en eux-mêmes, ou par leur correspondance avec des
  individus distincts de l'une des deux premières façons.

  On se donne des relations, en nombre quelconque, et chacune avec autant de places qu'on veut. Une
  loi dit quels groupes de marques, munis de ces relations, sont admis. On demande seulement que
  toute partie d'un groupe admis soit admise. On passe d'un stade à un autre en ajoutant des
  marques, sans rien changer aux relations des anciennes.

  Ce que ce fichier démontre :
  - une fois faites certaines marques, deux points se séparent de trois façons, et de trois
    seulement : l'un des deux est marqué, ou ils diffèrent en eux-mêmes, ou ils n'ont pas les mêmes
    relations avec les marques ;
  - tant que rien n'est marqué, on ne peut pas couper si et seulement si les points sont tous
    semblables en eux-mêmes. Cela vaut de n'importe quelle loi, et pas seulement de la ligne ;
  - ce qui est propre à la ligne vient de sa relation : une marque y sépare des points non marqués,
    ce qui n'arrive jamais dans une simple collection. Sur l'anneau, il en faut deux ;
  - une loi peut fermer des places : c'est le cas d'une série où des membres se suivent
    immédiatement. On ne la coupe pourtant pas tant que rien n'est marqué.
-/

namespace LoiGenerale

variable {K : Type} {a : K → Type}

/-! ### Relations, stades, passages -/

/-- Des relations entre les membres de S. La relation k a pour places `a k`. Elle vaut, ou non, de
ceux qui remplissent ses places. -/
abbrev Relations (a : K → Type) (S : Type) := ∀ k, (a k → S) → Prop

/-- Passer d'un stade à un autre : les marques différentes le restent, et leurs relations ne
changent pas. -/
structure Passage {S T : Type} (r : Relations a S) (r' : Relations a T) where
  vers : S → T
  distinct : Function.Injective vers
  garde : ∀ k v, r k v ↔ r' k (vers ∘ v)

namespace Passage

variable {S T U : Type} {r : Relations a S} {r' : Relations a T} {r'' : Relations a U}

theorem egal {f g : Passage r r'} (h : ∀ x, f.vers x = g.vers x) : f = g := by
  cases f with
  | mk f1 _ _ =>
    cases g with
    | mk g1 _ _ =>
      have e : f1 = g1 := funext h
      subst e
      rfl

/-- Un passage, puis un autre. -/
def puis (f : Passage r r') (g : Passage r' r'') : Passage r r'' where
  vers := g.vers ∘ f.vers
  distinct := g.distinct.comp f.distinct
  garde := fun k v => (f.garde k v).trans (g.garde k (f.vers ∘ v))

end Passage

/-- Une loi de relation. Elle dit quels groupes de marques, munis de leurs relations, sont admis.
Toute partie d'un groupe admis est admise. -/
structure Loi (a : K → Type) where
  admet : ∀ S : Type, Relations a S → Prop
  parties : ∀ {S T : Type} {r : Relations a S} {r' : Relations a T}, Passage r r' → admet T r' →
    admet S r

/-! ### Qualités et coupes -/

/-- Une qualité des points, une fois faites les marques M. Ce qui vaut d'un point à un stade vaut
encore de lui aux stades suivants. -/
structure Qualite (L : Loi a) {M : Type} (rM : Relations a M) where
  vaut : ∀ (S : Type) (r : Relations a S), Passage rM r → S → Prop
  persiste : ∀ (S T : Type) (r : Relations a S) (r' : Relations a T), L.admet S r → L.admet T r' →
    ∀ (i : Passage rM r) (g : Passage r r') (x : S), vaut S r i x → vaut T r' (i.puis g) (g.vers x)

/-- Une coupe : deux qualités telles que, à tout stade, tout point ait l'une, et qu'aucun n'ait
les deux. -/
structure Coupe (L : Loi a) {M : Type} (rM : Relations a M) where
  P : Qualite L rM
  Q : Qualite L rM
  tout : ∀ (S : Type) (r : Relations a S), L.admet S r → ∀ (i : Passage rM r) (x : S),
    P.vaut S r i x ∨ Q.vaut S r i x
  sans : ∀ (S : Type) (r : Relations a S), L.admet S r → ∀ (i : Passage rM r) (x : S),
    ¬ (P.vaut S r i x ∧ Q.vaut S r i x)

/-- Une fois faites les marques M, on ne peut pas couper : dans toute coupe, l'une des deux
qualités vaut de tous les points, à tous les stades. -/
def Indivisible (L : Loi a) {M : Type} (rM : Relations a M) : Prop :=
  ∀ c : Coupe L rM,
    (∀ (S : Type) (r : Relations a S), L.admet S r → ∀ (i : Passage rM r) (x : S), c.P.vaut S r i x) ∨
    ∀ (S : Type) (r : Relations a S), L.admet S r → ∀ (i : Passage rM r) (x : S), c.Q.vaut S r i x

/-- La même coupe, dans l'autre sens. -/
def Coupe.inverse {L : Loi a} {M : Type} {rM : Relations a M} (c : Coupe L rM) : Coupe L rM where
  P := c.Q
  Q := c.P
  tout := fun S r h i x => (c.tout S r h i x).symm
  sans := fun S r h i x hx => c.sans S r h i x ⟨hx.2, hx.1⟩

/-- Une qualité qu'aucun passage ne change donne une coupe : ceux qui l'ont, et les autres. -/
def coupeDe (L : Loi a) {M : Type} (rM : Relations a M)
    (V : ∀ (S : Type) (r : Relations a S), Passage rM r → S → Prop)
    (h : ∀ (S T : Type) (r : Relations a S) (r' : Relations a T) (i : Passage rM r)
      (g : Passage r r') (x : S), V S r i x ↔ V T r' (i.puis g) (g.vers x)) : Coupe L rM where
  P := ⟨V, fun S T r r' _ _ i g x hx => (h S T r r' i g x).mp hx⟩
  Q := ⟨fun S r i x => ¬ V S r i x, fun S T r r' _ _ i g x hx h1 =>
    hx ((h S T r r' i g x).mpr h1)⟩
  tout := fun _ _ _ _ _ => Classical.em _
  sans := fun _ _ _ _ _ hx => hx.2 hx.1

/-! ### Trois façons d'être distinct -/

/-- Les marques, et avec elles un point x, qui tient la place vide. -/
def avec {M S : Type} {rM : Relations a M} {r : Relations a S} (i : Passage rM r) (x : S) :
    Option M → S := fun o => o.elim x i.vers

theorem avec_puis {M S T : Type} {rM : Relations a M} {r : Relations a S} {r' : Relations a T}
    (i : Passage rM r) (g : Passage r r') (x : S) :
    g.vers ∘ avec i x = avec (i.puis g) (g.vers x) := by
  funext o
  cases o <;> rfl

theorem avec_distinct {M S : Type} {rM : Relations a M} {r : Relations a S} (i : Passage rM r)
    {x : S} (h : ∀ m, i.vers m ≠ x) : Function.Injective (avec i x) := by
  intro o o' e
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some m => exact absurd e.symm (h m)
  | some m =>
    cases o' with
    | none => exact absurd e (h m)
    | some m' => exact congrArg some (i.distinct e)

/-- « For individuals can only be distinct from one another in three ways » (CP 3.568). Une fois
faites les marques M, une coupe sépare x de y si et seulement si ce sont deux points et que :
l'un des deux est marqué ; ou ils diffèrent en eux-mêmes ; ou ils n'ont pas les mêmes relations
avec les marques. -/
theorem trois_facons (L : Loi a) {M S : Type} {rM : Relations a M} {r : Relations a S}
    (hS : L.admet S r) (i : Passage rM r) (x y : S) :
    (∃ c : Coupe L rM, c.P.vaut S r i x ∧ c.Q.vaut S r i y) ↔
      x ≠ y ∧ ((∃ m, i.vers m = x ∨ i.vers m = y) ∨
        (∃ k, ¬ (r k (fun _ => x) ↔ r k (fun _ => y))) ∨
        ∃ k v, (∃ p m, v p = some m) ∧ ¬ (r k (avec i x ∘ v) ↔ r k (avec i y ∘ v))) := by
  constructor
  · rintro ⟨c, hx, hy⟩
    refine ⟨fun e => c.sans S r hS i x ⟨hx, e ▸ hy⟩, ?_⟩
    by_contra hno
    rw [not_or, not_or] at hno
    obtain ⟨h1, h2, h3⟩ := hno
    have hx' : ∀ m, i.vers m ≠ x := fun m e => h1 ⟨m, Or.inl e⟩
    have hy' : ∀ m, i.vers m ≠ y := fun m e => h1 ⟨m, Or.inr e⟩
    have memes : ∀ k v, r k (avec i x ∘ v) ↔ r k (avec i y ∘ v) := by
      intro k v
      by_cases hv : ∃ p m, v p = some m
      · by_contra h
        exact h3 ⟨k, v, hv, h⟩
      · have hv' : v = fun _ => none := by
          funext p
          cases hp : v p with
          | none => rfl
          | some m => exact absurd ⟨p, m, hp⟩ hv
        subst hv'
        by_contra h
        exact h2 ⟨k, h⟩
    let ρ : Relations a (Option M) := fun k v => r k (avec i x ∘ v)
    let gx : Passage ρ r := ⟨avec i x, avec_distinct i hx', fun _ _ => Iff.rfl⟩
    let gy : Passage ρ r := ⟨avec i y, avec_distinct i hy', memes⟩
    let j : Passage rM ρ := ⟨some, Option.some_injective M, fun k v => i.garde k v⟩
    have ex : j.puis gx = i := Passage.egal fun _ => rfl
    have ey : j.puis gy = i := Passage.egal fun _ => rfl
    have hρ : L.admet (Option M) ρ := L.parties gx hS
    rcases c.tout (Option M) ρ hρ j none with h | h
    · have h4 := c.P.persiste (Option M) S ρ r hρ hS j gy none h
      rw [ey] at h4
      exact c.sans S r hS i y ⟨h4, hy⟩
    · have h4 := c.Q.persiste (Option M) S ρ r hρ hS j gx none h
      rw [ex] at h4
      exact c.sans S r hS i x ⟨hx, h4⟩
  · rintro ⟨hxy, ⟨m, hm | hm⟩ | ⟨k, hk⟩ | ⟨k, v, _, hk⟩⟩
    · exact ⟨coupeDe L rM (fun _ _ i z => z = i.vers m)
        (fun _ _ _ _ _ g _ => ⟨fun e => congrArg g.vers e, fun e => g.distinct e⟩),
        hm.symm, fun e => hxy (hm.symm.trans e.symm)⟩
    · exact ⟨(coupeDe L rM (fun _ _ i z => z = i.vers m)
        (fun _ _ _ _ _ g _ => ⟨fun e => congrArg g.vers e, fun e => g.distinct e⟩)).inverse,
        fun e => hxy (e.trans hm), hm.symm⟩
    · let c := coupeDe L rM (fun _ r _ z => r k fun _ => z)
        (fun _ _ _ _ _ g z => g.garde k fun _ => z)
      by_cases h : r k fun _ => x
      · exact ⟨c, h, fun h1 => hk ⟨fun _ => h1, fun _ => h⟩⟩
      · refine ⟨c.inverse, h, ?_⟩
        by_contra h1
        exact hk ⟨fun h2 => absurd h2 h, fun h2 => absurd h2 h1⟩
    · let c := coupeDe L rM (fun _ r i z => r k (avec i z ∘ v))
        (fun _ _ _ r' i g z => by
          have h := g.garde k (avec i z ∘ v)
          have e : g.vers ∘ (avec i z ∘ v) = avec (i.puis g) (g.vers z) ∘ v := by
            rw [← avec_puis i g z]
            rfl
          rw [e] at h
          exact h)
      by_cases h : r k (avec i x ∘ v)
      · exact ⟨c, h, fun h1 => hk ⟨fun _ => h1, fun _ => h⟩⟩
      · refine ⟨c.inverse, h, ?_⟩
        by_contra h1
        exact hk ⟨fun h2 => absurd h2 h, fun h2 => absurd h2 h1⟩

/-! ### Tant que rien n'est marqué -/

/-- Tant que rien n'est marqué, on ne peut pas couper si et seulement si les points sont tous
semblables en eux-mêmes. -/
theorem indivisible_ssi_semblables (L : Loi a) {M : Type} [IsEmpty M] (rM : Relations a M) :
    Indivisible L rM ↔ ∀ (S T : Type) (r : Relations a S) (r' : Relations a T), L.admet S r →
      L.admet T r' → Passage rM r → Passage rM r' → ∀ (x : S) (y : T) (k : K),
        (r k (fun _ => x) ↔ r' k (fun _ => y)) := by
  constructor
  · intro h S T r r' hS hT i i' x y k
    rcases h (coupeDe L rM (fun _ r _ z => r k fun _ => z)
      (fun _ _ _ _ _ g z => g.garde k fun _ => z)) with h1 | h1
    · exact ⟨fun _ => h1 T r' hT i' y, fun _ => h1 S r hS i x⟩
    · exact ⟨fun h2 => absurd h2 (h1 S r hS i x), fun h2 => absurd h2 (h1 T r' hT i' y)⟩
  · intro h c
    by_cases h0 : ∃ (S : Type) (r : Relations a S) (_ : L.admet S r) (_ : Passage rM r) (_ : S), True
    · obtain ⟨S₀, r₀, h₀, i₀, x₀, -⟩ := h0
      let ρ : Relations a Unit := fun k _ => r₀ k fun _ => x₀
      let g : ∀ (T : Type) (r' : Relations a T), L.admet T r' → Passage rM r' → T → Passage ρ r' :=
        fun T r' hT i' y => ⟨fun _ => y, fun _ _ _ => rfl, fun k _ =>
          h S₀ T r₀ r' h₀ hT i₀ i' x₀ y k⟩
      let j : Passage rM ρ := ⟨fun m => isEmptyElim m, fun m => isEmptyElim m, fun k v => by
        have e : i₀.vers ∘ v = fun _ => x₀ := funext fun p => isEmptyElim (v p)
        have h1 := i₀.garde k v
        rw [e] at h1
        exact h1⟩
      have hρ : L.admet Unit ρ := L.parties (g S₀ r₀ h₀ i₀ x₀) h₀
      have e : ∀ (T : Type) (r' : Relations a T) (hT : L.admet T r') (i' : Passage rM r') (y : T),
          j.puis (g T r' hT i' y) = i' := fun _ _ _ _ _ => Passage.egal fun m => isEmptyElim m
      rcases c.tout Unit ρ hρ j () with h1 | h1
      · refine Or.inl fun T r' hT i' y => ?_
        have h2 := c.P.persiste Unit T ρ r' hρ hT j (g T r' hT i' y) () h1
        rw [e T r' hT i' y] at h2
        exact h2
      · refine Or.inr fun T r' hT i' y => ?_
        have h2 := c.Q.persiste Unit T ρ r' hρ hT j (g T r' hT i' y) () h1
        rw [e T r' hT i' y] at h2
        exact h2
    · exact Or.inl fun S r hS i x => absurd ⟨S, r, hS, i, x, trivial⟩ h0

/-! ### Trois lois -/

/-- La loi d'une simple collection : aucune relation. -/
def collection : Loi (fun _ : Empty => Unit) where
  admet := fun _ _ => True
  parties := fun _ _ => trivial

/-- Une simple collection, prise en général, ne se coupe pas non plus tant que rien n'est marqué. -/
theorem collection_indivisible {M : Type} [IsEmpty M] (rM : Relations (fun _ : Empty => Unit) M) :
    Indivisible collection rM :=
  (indivisible_ssi_semblables collection rM).mpr fun _ _ _ _ _ _ _ _ _ _ k => k.elim

/-- Dans une simple collection, des marques ne séparent jamais deux points non marqués. -/
theorem collection_reste {M S : Type} {rM : Relations (fun _ : Empty => Unit) M}
    {r : Relations (fun _ : Empty => Unit) S} (i : Passage rM r) {x y : S}
    (hx : ∀ m, i.vers m ≠ x) (hy : ∀ m, i.vers m ≠ y) :
    ¬ ∃ c : Coupe collection rM, c.P.vaut S r i x ∧ c.Q.vaut S r i y := by
  intro h
  rcases ((trois_facons collection trivial i x y).mp h).2 with ⟨m, hm | hm⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · exact hx m hm
  · exact hy m hm
  · exact k.elim
  · exact k.elim

/-- Deux points mis aux deux places d'une relation. -/
def paire {S : Type} (x y : S) : Bool → S := fun b => cond b y x

theorem paire_vers {S T : Type} (f : S → T) (x y : S) : f ∘ paire x y = paire (f x) (f y) := by
  funext b
  cases b <;> rfl

theorem paire_soi {S : Type} (x : S) : (fun _ : Bool => x) = paire x x := by
  funext b
  cases b <;> rfl

/-- La loi de la ligne : une relation « avant », à deux places, qui range les marques. -/
def ligne : Loi (fun _ : Unit => Bool) where
  admet := fun S r => (∀ x : S, ¬ r () (paire x x)) ∧
    (∀ x y z : S, r () (paire x y) → r () (paire y z) → r () (paire x z)) ∧
    ∀ x y : S, r () (paire x y) ∨ x = y ∨ r () (paire y x)
  parties := by
    intro S T r r' f h
    have e : ∀ x y, r () (paire x y) ↔ r' () (paire (f.vers x) (f.vers y)) := by
      intro x y
      rw [← paire_vers]
      exact f.garde () (paire x y)
    refine ⟨fun x hx => h.1 _ ((e x x).mp hx), fun x y z h1 h2 =>
      (e x z).mpr (h.2.1 _ _ _ ((e x y).mp h1) ((e y z).mp h2)), fun x y => ?_⟩
    rcases h.2.2 (f.vers x) (f.vers y) with h1 | h1 | h1
    · exact Or.inl ((e x y).mpr h1)
    · exact Or.inr (Or.inl (f.distinct h1))
    · exact Or.inr (Or.inr ((e y x).mpr h1))

/-- La ligne, prise en général, ne se coupe pas tant que rien n'est marqué. -/
theorem ligne_indivisible {M : Type} [IsEmpty M] (rM : Relations (fun _ : Unit => Bool) M) :
    Indivisible ligne rM := by
  refine (indivisible_ssi_semblables ligne rM).mpr fun S T r r' hS hT _ _ x y k => ?_
  rw [paire_soi, paire_soi]
  exact ⟨fun h => absurd h (hS.1 x), fun h => absurd h (hT.1 y)⟩

/-- Une marque sépare, sur la ligne, un point qui la précède d'un point qui la suit, sans qu'aucun
des deux soit marqué. -/
theorem ligne_coupee {M S : Type} {rM : Relations (fun _ : Unit => Bool) M}
    {r : Relations (fun _ : Unit => Bool) S} (hS : ligne.admet S r) (i : Passage rM r) {x y : S}
    {m : M} (hx : r () (paire x (i.vers m))) (hy : r () (paire (i.vers m) y)) :
    ∃ c : Coupe ligne rM, c.P.vaut S r i x ∧ c.Q.vaut S r i y := by
  have h1 : ¬ r () (paire y (i.vers m)) := fun h => hS.1 y (hS.2.1 _ _ _ h hy)
  refine (trois_facons ligne hS i x y).mpr ⟨fun e => h1 (e ▸ hx), Or.inr (Or.inr
    ⟨(), paire none (some m), ⟨true, m, rfl⟩, fun h => h1 ?_⟩)⟩
  have ex : avec i x ∘ paire none (some m) = paire x (i.vers m) := paire_vers _ _ _
  have ey : avec i y ∘ paire none (some m) = paire y (i.vers m) := paire_vers _ _ _
  rw [ex, ey] at h
  exact h.mp hx

/-- La loi d'une collection dont chaque membre est rouge ou ne l'est pas : une relation à une seule
place. -/
def couleur : Loi (fun _ : Unit => Unit) where
  admet := fun _ _ => True
  parties := fun _ _ => trivial

/-- Si les points diffèrent en eux-mêmes, on peut couper sans rien marquer. -/
theorem couleur_coupee : ¬ Indivisible couleur (fun _ v => (v ()).elim : Relations _ Empty) := by
  intro h
  have h1 := (indivisible_ssi_semblables couleur _).mp h Unit Unit (fun _ _ => True)
    (fun _ _ => False) trivial trivial
    ⟨fun e => e.elim, fun e => e.elim, fun _ v => (v ()).elim⟩
    ⟨fun e => e.elim, fun e => e.elim, fun _ v => (v ()).elim⟩ () () ()
  exact h1.mp trivial

/-! ### Combien de marques faut-il ? -/

/-- Si des marques séparent deux points non marqués et semblables en eux-mêmes, elles le font par
une relation dont une place au moins reste au point. Une relation à deux places n'emploie donc
qu'une marque, une relation à trois places deux marques au plus, et ainsi de suite. -/
theorem une_place_libre (L : Loi a) {M S : Type} {rM : Relations a M} {r : Relations a S}
    (hS : L.admet S r) (i : Passage rM r) {x y : S}
    (h : ∃ c : Coupe L rM, c.P.vaut S r i x ∧ c.Q.vaut S r i y)
    (hx : ∀ m, i.vers m ≠ x) (hy : ∀ m, i.vers m ≠ y)
    (h0 : ∀ k, (r k (fun _ => x) ↔ r k (fun _ => y))) :
    ∃ k v, (∃ p, v p = none) ∧ ¬ (r k (avec i x ∘ v) ↔ r k (avec i y ∘ v)) := by
  rcases ((trois_facons L hS i x y).mp h).2 with ⟨m, hm | hm⟩ | ⟨k, hk⟩ | ⟨k, v, _, hk⟩
  · exact absurd hm (hx m)
  · exact absurd hm (hy m)
  · exact absurd (h0 k) hk
  · refine ⟨k, v, ?_, hk⟩
    by_contra hno
    have e : avec i x ∘ v = avec i y ∘ v := by
      funext p
      cases hp : v p with
      | none => exact absurd ⟨p, hp⟩ hno
      | some m =>
        change avec i x (v p) = avec i y (v p)
        rw [hp]
        rfl
    exact hk (by rw [e])

/-- Les trois places d'une relation entre trois individus. -/
inductive Place3
  | un
  | deux
  | trois

/-- Trois points mis aux trois places d'une relation. -/
def triple {S : Type} (x y z : S) : Place3 → S
  | .un => x
  | .deux => y
  | .trois => z

theorem triple_vers {S T : Type} (f : S → T) (x y z : S) :
    f ∘ triple x y z = triple (f x) (f y) (f z) := by
  funext p
  cases p <;> rfl

theorem triple_de {S : Type} (w : Place3 → S) :
    w = triple (w Place3.un) (w Place3.deux) (w Place3.trois) := by
  funext p
  cases p <;> rfl

/-- La loi de la ligne qui revient sur elle-même : une relation à trois places, « en tournant
toujours dans le même sens, on rencontre x, puis y, puis z ». -/
def anneau : Loi (fun _ : Unit => Place3) where
  admet := fun S r => (∀ x y z : S, r () (triple x y z) → r () (triple y z x)) ∧
    (∀ x y z : S, r () (triple x y z) → ¬ r () (triple z y x)) ∧
    (∀ x y z w : S, r () (triple x y z) → r () (triple x z w) → r () (triple x y w)) ∧
    ∀ x y z : S, x ≠ y → y ≠ z → z ≠ x → r () (triple x y z) ∨ r () (triple z y x)
  parties := by
    intro S T r r' f h
    have e : ∀ x y z, r () (triple x y z) ↔
        r' () (triple (f.vers x) (f.vers y) (f.vers z)) := by
      intro x y z
      rw [← triple_vers]
      exact f.garde () (triple x y z)
    refine ⟨fun x y z h1 => (e y z x).mpr (h.1 _ _ _ ((e x y z).mp h1)),
      fun x y z h1 h2 => h.2.1 _ _ _ ((e x y z).mp h1) ((e z y x).mp h2),
      fun x y z w h1 h2 =>
        (e x y w).mpr (h.2.2.1 _ _ _ _ ((e x y z).mp h1) ((e x z w).mp h2)),
      fun x y z h1 h2 h3 => ?_⟩
    rcases h.2.2.2 (f.vers x) (f.vers y) (f.vers z) (fun q => h1 (f.distinct q))
      (fun q => h2 (f.distinct q)) (fun q => h3 (f.distinct q)) with h4 | h4
    · exact Or.inl ((e x y z).mpr h4)
    · exact Or.inr ((e z y x).mpr h4)

/-- Sur l'anneau, la relation ne vaut que de trois points différents. -/
theorem anneau_trois {S : Type} {r : Relations (fun _ : Unit => Place3) S}
    (h : anneau.admet S r) {x y z : S} (h1 : r () (triple x y z)) : x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  have h2 := h.1 _ _ _ h1
  have h3 := h.1 _ _ _ h2
  refine ⟨?_, ?_, ?_⟩
  · intro e
    subst e
    exact h.2.1 _ _ _ h2 h2
  · intro e
    subst e
    exact h.2.1 _ _ _ h3 h3
  · intro e
    subst e
    exact h.2.1 _ _ _ h1 h1

/-- L'anneau, pris en général, ne se coupe pas tant que rien n'est marqué. -/
theorem anneau_indivisible {M : Type} [IsEmpty M] (rM : Relations (fun _ : Unit => Place3) M) :
    Indivisible anneau rM := by
  refine (indivisible_ssi_semblables anneau rM).mpr fun S T r r' hS hT _ _ x y k => ?_
  have e : ∀ (U : Type) (z : U), (fun _ : Place3 => z) = triple z z z := fun U z => by
    funext p
    cases p <;> rfl
  rw [e S x, e T y]
  exact ⟨fun h => absurd rfl (anneau_trois hS h).1, fun h => absurd rfl (anneau_trois hT h).1⟩

/-- Sur l'anneau, une seule marque ne sépare jamais deux points non marqués : la première marque
ouvre l'anneau, elle ne le partage pas. -/
theorem anneau_une_marque {M S : Type} [Subsingleton M]
    {rM : Relations (fun _ : Unit => Place3) M} {r : Relations (fun _ : Unit => Place3) S}
    (hS : anneau.admet S r) (i : Passage rM r) {x y : S} (hx : ∀ m, i.vers m ≠ x)
    (hy : ∀ m, i.vers m ≠ y) :
    ¬ ∃ c : Coupe anneau rM, c.P.vaut S r i x ∧ c.Q.vaut S r i y := by
  have q : ∀ o o' : Option M, o ≠ o' → (o = none ∧ o' ≠ none) ∨ (o ≠ none ∧ o' = none) := by
    intro o o' h
    cases o with
    | none => exact Or.inl ⟨rfl, fun e => h e.symm⟩
    | some m =>
      cases o' with
      | none => exact Or.inr ⟨Option.some_ne_none m, rfl⟩
      | some m' => exact absurd (congrArg some (Subsingleton.elim m m')) h
  have jamais : ∀ (z : S) (v : Place3 → Option M), ¬ r () (avec i z ∘ v) := by
    intro z v h
    have h' : r () (triple (avec i z (v Place3.un)) (avec i z (v Place3.deux))
        (avec i z (v Place3.trois))) := by
      have e := triple_de (avec i z ∘ v)
      rw [e] at h
      exact h
    obtain ⟨h1, h2, h3⟩ := anneau_trois hS h'
    have k1 : v Place3.un ≠ v Place3.deux := fun e => h1 (congrArg (avec i z) e)
    have k2 : v Place3.deux ≠ v Place3.trois := fun e => h2 (congrArg (avec i z) e)
    have k3 : v Place3.trois ≠ v Place3.un := fun e => h3 (congrArg (avec i z) e)
    rcases q _ _ k1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rcases q _ _ k2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact a2 b1
      · exact k3 (b2.trans a1.symm)
    · rcases q _ _ k2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · rcases q _ _ k3 with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · exact b2 c1
        · exact a1 c2
      · exact b1 a2
  intro h
  rcases ((trois_facons anneau hS i x y).mp h).2 with ⟨m, hm | hm⟩ | ⟨⟨⟩, hk⟩ | ⟨⟨⟩, v, _, hk⟩
  · exact hx m hm
  · exact hy m hm
  · exact hk ⟨fun h1 => absurd h1 (jamais x fun _ => none),
      fun h1 => absurd h1 (jamais y fun _ => none)⟩
  · exact hk ⟨fun h1 => absurd h1 (jamais x v), fun h1 => absurd h1 (jamais y v)⟩

/-- Deux marques y suffisent : elles séparent les points d'un arc de ceux de l'autre. -/
theorem anneau_coupe {M S : Type} {rM : Relations (fun _ : Unit => Place3) M}
    {r : Relations (fun _ : Unit => Place3) S} (hS : anneau.admet S r) (i : Passage rM r)
    {x y : S} {m n : M} (hx : r () (triple (i.vers m) x (i.vers n)))
    (hy : r () (triple (i.vers n) y (i.vers m))) :
    ∃ c : Coupe anneau rM, c.P.vaut S r i x ∧ c.Q.vaut S r i y := by
  have h1 : ¬ r () (triple (i.vers m) y (i.vers n)) := hS.2.1 _ _ _ hy
  refine (trois_facons anneau hS i x y).mpr ⟨fun e => h1 (e ▸ hx), Or.inr (Or.inr
    ⟨(), triple (some m) none (some n), ⟨Place3.un, m, rfl⟩, fun h => h1 ?_⟩)⟩
  have ex : avec i x ∘ triple (some m) none (some n) = triple (i.vers m) x (i.vers n) :=
    triple_vers _ _ _ _
  have ey : avec i y ∘ triple (some m) none (some n) = triple (i.vers m) y (i.vers n) :=
    triple_vers _ _ _ _
  rw [ex, ey] at h
  exact h.mp hx

/-! ### Une loi qui ferme des places -/

/-- La loi d'une série où des membres peuvent se suivre immédiatement. La relation `false` est
« avant », et range les membres en ligne. La relation `true` est « juste avant » : si elle vaut de
x et de y, x est avant y, et rien ne peut venir entre eux. -/
def serie : Loi (fun _ : Bool => Bool) where
  admet := fun S r => ligne.admet S (fun _ => r false) ∧
    (∀ x y : S, r true (paire x y) → r false (paire x y)) ∧
    ∀ x y z : S, r true (paire x y) → ¬ (r false (paire x z) ∧ r false (paire z y))
  parties := by
    intro S T r r' f h
    have e : ∀ k x y, r k (paire x y) ↔ r' k (paire (f.vers x) (f.vers y)) := by
      intro k x y
      rw [← paire_vers]
      exact f.garde k (paire x y)
    refine ⟨?_, fun x y h1 => (e false x y).mpr (h.2.1 _ _ ((e true x y).mp h1)),
      fun x y z h1 h2 => h.2.2 _ _ (f.vers z) ((e true x y).mp h1)
        ⟨(e false x z).mp h2.1, (e false z y).mp h2.2⟩⟩
    have g : Passage (fun _ : Unit => r false) (fun _ : Unit => r' false) :=
      ⟨f.vers, f.distinct, fun _ v => f.garde false v⟩
    exact ligne.parties g h.1

/-- Une telle série, prise en général, ne se coupe pas non plus tant que rien n'est marqué. -/
theorem serie_indivisible {M : Type} [IsEmpty M] (rM : Relations (fun _ : Bool => Bool) M) :
    Indivisible serie rM := by
  refine (indivisible_ssi_semblables serie rM).mpr fun S T r r' hS hT _ _ x y k => ?_
  rw [paire_soi, paire_soi]
  cases k with
  | false => exact ⟨fun h => absurd h (hS.1.1 x), fun h => absurd h (hT.1.1 y)⟩
  | true =>
    exact ⟨fun h => absurd (hS.2.1 x x h) (hS.1.1 x), fun h => absurd (hT.2.1 y y h) (hT.1.1 y)⟩

/-- Mais il n'y a plus de place entre deux membres qui se suivent, à aucun stade ultérieur. -/
theorem serie_sans_place {M S : Type} {rM : Relations (fun _ : Bool => Bool) M}
    {r : Relations (fun _ : Bool => Bool) S} (hS : serie.admet S r) (i : Passage rM r) {m n : M}
    (h : rM true (paire m n)) (z : S) :
    ¬ (r false (paire (i.vers m) z) ∧ r false (paire z (i.vers n))) := by
  have h1 := (i.garde true (paire m n)).mp h
  rw [paire_vers] at h1
  exact hS.2.2 _ _ z h1

end LoiGenerale
