import EFX4.Connectives

namespace Fair

structure Theory where
  bg : Background
  book : Book
  deriving Inhabited

namespace Theory
open Logic

def pool (t : Theory) := t.bg.pool
def deck (t : Theory) := t.bg.deck
def good (t : Theory) := t.bg.good

def encode (t : Theory) : Snap → Result
  | .num k => .wrap ((codes t.pool).val ((codes t.pool).num k))
  | .prop b => .wrap ((codes t.pool).truth b)
  | .param i => .wrap ((codes t.pool).val (t.pool.readVar (Deck.paramN i)))
  | .card d => .wrap ((codes t.pool).val (t.deck.card t.pool d))
  | .pay i d b => .wrap ((codes t.pool).val (t.deck.payment t.pool i d b))
  | .un o x => .wrap ((codes t.pool).unary o (t.encode x).out)
  | .bin o x y => .unite t.pool o (t.encode x) (t.encode y)
  | .cond b p x y => .wrap ((codes t.pool).choose b (t.encode p).out (t.encode x).out (t.encode y).out)
  | .all k d p => .wrap ((codes t.pool).pred (t.book.code t.pool (.all k d p)))

def literal (t : Theory) (x : Snap) : BCode := (t.encode x).out.2
def group (t : Theory) (xs : List Snap) : BCode := (codes t.pool).all (xs.map t.literal)

variable {G : Type} [Fintype G] [DecidableEq G]

noncomputable def world (t : Theory) (m : Market G) (u : SetEnv G) :=
  t.deck.world m u (t.book.meaning m u)

variable {t : Theory} (ht : t.good) (m : Market G) (u : SetEnv G)
include ht

theorem valid : t.pool.valid := Background.valid ht

theorem encode_ok (f : Snap) :
    Result.Ok t.pool (t.world m u) (t.encode f) (f.denote m u) := by
  have ha := valid ht
  have h := codes_ok ha (t.world m u)
  induction f with
  | num i => exact Result.wrap_ok (Tracks.real ha (h.num i))
  | prop b => exact Result.wrap_ok (Tracks.truth ha b)
  | param i => exact Result.wrap_ok (Tracks.real ha (Deck.Check.scalar_ok m u _ i))
  | card d => exact Result.wrap_ok (Tracks.real ha (Deck.Check.card_ok m u _ ha d))
  | pay i d b => exact Result.wrap_ok (Tracks.real ha (Deck.Check.payment_ok m u _ ha i d b))
  | un o x ih => exact Result.wrap_ok (Tracks.unary ha o ih.out)
  | bin o x y ix iy => exact Result.unite_ok ha o ix iy
  | cond b p x y ip ix iy => exact Result.wrap_ok (Tracks.cond ha b ip.out ix.out iy.out)
  | all k d p =>
    have g := t.book.code_ok t.pool t.deck m u (.all k d p)
    exact Result.wrap_ok (Tracks.prop ha g)

theorem literal_ok (f : Snap) :
    RepB t.pool (t.world m u) (t.literal f) (f.denote m u).2 :=
  (encode_ok ht m u f).out.2

theorem group_ok (fs : List Snap) :
    RepB t.pool (t.world m u) (t.group fs) (∀ f ∈ fs, (f.denote m u).2) := by
  rw [←all_map fs (fun f : Snap => (f.denote m u).2)]
  exact (codes_ok (valid ht) _).all (rel_map fun f _ => literal_ok ht m u f)

end Theory
end Fair
