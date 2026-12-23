import EFX4.Instruction

namespace Fair

inductive Program where
  | done
  | step (i : Instruction) (next : Program)
  | block (p : Scope) (body next : Program)
  deriving Inhabited

namespace Program

def run (prior : Array Claim) (t : Theory) (s : State) : Program → Option State
  | .done => some s
  | .step i next => do
    let r ← i.run prior t s
    next.run prior t r
  | .block p body next => do
    let r ← body.run prior t (p.enter t s)
    let u ← Instruction.takeIf (p.check t s r) (p.exit t s r)
    next.run prior t u

theorem sound {G : Type} [Fintype G] [DecidableEq G] {prior : Array Claim} {t : Theory}
    {s s' : State} (hp : Verified G prior) (ht : t.good) (m : Market G)
    {p : Program} (h : p.run prior t s = some s') : State.Progress t m s s' := by
  induction p generalizing s s' with
  | done => cases h; exact State.Progress.refl _ _ _
  | step i next ih =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,he⟩ := h
    exact (Instruction.sound hp ht m hr).trans (ih he)
  | block p body next ib inext =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,u,hu,he⟩ := h
    obtain ⟨g,rfl⟩ := Instruction.takeIf_ok hu
    exact (Scope.sound ht (ib hr) g).trans (inext he)

end Program

structure Script where
  t : Theory
  p : Program
  witnesses : List Diagram
  deriving Inhabited

namespace Script

def check (d : Script) (prior : Array Claim) (c : Claim) : Bool :=
  d.t.good &&
  match d.p.run prior d.t (c.beginState d.t) with
  | some s => c.conclude s d.t d.witnesses
  | none => false

theorem sound {G : Type} [Fintype G] [DecidableEq G] {prior : Array Claim} {c : Claim}
    {d : Script} (hp : Verified G prior) (h : d.check prior c) : c.TrueOn G := by
  rw [check,Bool.and_eq_true] at h
  obtain ⟨ht,h⟩ := h
  split at h
  next s hr => exact Claim.close ht (fun m => Program.sound hp ht m hr) h
  next => contradiction
end Script

end Fair
