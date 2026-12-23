import EFX4.Invoke

namespace Fair

/-! Introduce the arbitrary inputs of the statement and verify the proposed
witnesses after the proof has run. -/
namespace Claim

def inputs (c : Claim) : Values Diagram := Space.fill c.ins .initial 0
def beginState (c : Claim) (t : Theory) : State :=
  (State.start t c.ins.length).add t (c.requires.snap c.inputs)
def conclude (c : Claim) (s : State) (t : Theory) (xs : List Diagram) : Bool :=
  (s.n ≤ Term.limit) && bounded xs s.n &&
  Space.allows s t c.outs c.inputs xs &&
  s.known t (c.ensures.snap (Space.plug c.outs c.inputs xs))

theorem inputs_bound (c : Claim) : c.inputs.Within c.ins.length := by
  simpa [inputs] using Space.fill_bound (Values.initial_within 0) c.ins

theorem close {G : Type} [Fintype G] [DecidableEq G] {t : Theory}
    {c : Claim} {s : State} {xs : List Diagram} (ht : t.good)
    (hp : ∀ m : Market G, State.Progress t m (c.beginState t) s)
    (hc : c.conclude s t xs) : c.TrueOn G := by
  intro m v h req
  simp only [conclude,Bool.and_eq_true,decide_eq_true_eq,bounded_iff] at hc
  obtain ⟨⟨⟨hl,hx⟩,ha⟩,hg⟩ := hc
  have bound : c.ins.length ≤ s.n := (hp m).1
  have hn := bound.trans hl
  let z : SetEnv G := fun _ => ∅
  rw [←Values.initial_render z] at h
  obtain ⟨u,_,hv⟩ := Space.realize (Values.initial_within 0) h
  have hv' : c.inputs.render u = v := hv
  have valid : State.Valid t m (c.beginState t) u := by
    apply (State.start_valid ht m c.ins.length u).add ht
    intro w hw
    rw [Term.snap_ok m w c.inputs_bound hn,←Values.render_agree c.inputs_bound hw,hv']
    exact req
  obtain ⟨w,hw,ok⟩ := (hp m).2 u valid
  have eh : c.inputs.render w = v := (Values.render_agree c.inputs_bound hw).symm.trans hv'
  refine ⟨(Space.plug c.outs c.inputs xs).render w,?_,?_⟩
  · rw [←eh]
    exact Space.plug_sound ok.here ht ha
  · have hh := ok.here.known ht hg
    rw [Term.snap_ok m w (Space.plug_bound (c.inputs_bound.mono bound) hx _) hl] at hh
    exact hh

end Claim
end Fair
