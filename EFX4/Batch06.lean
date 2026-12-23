import EFX4.Claims

/-! Check proof data for 241–287. -/
namespace Fair.Four

private def batchData06 : List String :=
  [ include_str "data/241.txt",
    include_str "data/242.txt",
    include_str "data/243.txt",
    include_str "data/244.txt",
    include_str "data/245.txt",
    include_str "data/246.txt",
    include_str "data/247.txt",
    include_str "data/248.txt",
    include_str "data/249.txt",
    include_str "data/250.txt",
    include_str "data/251.txt",
    include_str "data/252.txt",
    include_str "data/253.txt",
    include_str "data/254.txt",
    include_str "data/255.txt",
    include_str "data/256.txt",
    include_str "data/257.txt",
    include_str "data/258.txt",
    include_str "data/259.txt",
    include_str "data/260.txt",
    include_str "data/261.txt",
    include_str "data/262.txt",
    include_str "data/263.txt",
    include_str "data/264.txt",
    include_str "data/265.txt",
    include_str "data/266.txt",
    include_str "data/267.txt",
    include_str "data/268.txt",
    include_str "data/269.txt",
    include_str "data/270.txt",
    include_str "data/271.txt",
    include_str "data/272.txt",
    include_str "data/273.txt",
    include_str "data/274.txt",
    include_str "data/275.txt",
    include_str "data/276.txt",
    include_str "data/277.txt",
    include_str "data/278.txt",
    include_str "data/279.txt",
    include_str "data/280.txt",
    include_str "data/281.txt",
    include_str "data/282.txt",
    include_str "data/283.txt",
    include_str "data/284.txt",
    include_str "data/285.txt",
    include_str "data/286.txt",
    include_str "data/287.txt" ]

private theorem verified06 : batch catalog 240 batchData06 = true := by native_decide

theorem extend06 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 240) : Certified G catalog 287 := by
  have result := h.extend verified06
  have countData : batchData06.length = 47 := rfl
  rw [countData] at result
  exact result

end Fair.Four
