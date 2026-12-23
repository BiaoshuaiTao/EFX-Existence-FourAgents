import EFX4.Claims

/-! Explicit reconstructed target, separately checked against the opaque data. -/
namespace Fair.Four
open Term

def badGap (i : Nat) : Formula :=
  let a : Formula := .pay i (.bound 0 0) false
  let b : Formula := .pay i (.bound 0 1) false
  .bin .conj (.bin .lt b a) (.bin .le a (.bin .add b (.pay i (.free 1) false)))

def requirement : Formula :=
  .bin .conj (.bin .eqR (.card (.free 1)) (.num 1))
    (.bin .conj (.bin .eqR (.card (.inter (.free 1) (.free 0))) (.num 0))
      (.all 2 (.free 0) (.un .neg
        (.bin .disj (badGap 0) (.bin .disj (badGap 1)
          (.bin .disj (badGap 2) (badGap 3)))))))

def AB : SWord := .diff (.free 0) (.free 9)
def ABC : SWord := .diff AB (.free 10)
def lastPart : SWord := .diff ABC (.free 11)

def part : Nat → SWord
  | 0 => .free 9
  | 1 => .free 10
  | 2 => .free 11
  | _ => lastPart

def noEnvy (i j : Nat) : Formula :=
  .bin .le (.pay i (part j) true) (.pay i (part i) false)

def conclusion : Formula :=
  Read.joinList true [noEnvy 0 1, noEnvy 1 0, noEnvy 2 1,
    noEnvy 1 2, noEnvy 0 2, noEnvy 0 3, noEnvy 1 3, noEnvy 2 0,
    noEnvy 2 3, noEnvy 3 0, noEnvy 3 1, noEnvy 3 2]

def target : Claim where
  ins := [(0,.top),(1,.diff .top (.free 0))]
  requires := requirement
  outs := [(9,.free 0),(10,AB),(11,ABC)]
  ensures := conclusion

theorem entry : catalog[470]? = some target := by native_decide

end Fair.Four
