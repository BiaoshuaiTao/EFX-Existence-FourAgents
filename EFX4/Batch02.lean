import EFX4.Claims

/-! Check proof data for 56–106. -/
namespace Fair.Four

private def batchData02 : List String :=
  [ include_str "data/056.txt",
    include_str "data/057.txt",
    include_str "data/058.txt",
    include_str "data/059.txt",
    include_str "data/060.txt",
    include_str "data/061.txt",
    include_str "data/062.txt",
    include_str "data/063.txt",
    include_str "data/064.txt",
    include_str "data/065.txt",
    include_str "data/066.txt",
    include_str "data/067.txt",
    include_str "data/068.txt",
    include_str "data/069.txt",
    include_str "data/070.txt",
    include_str "data/071.txt",
    include_str "data/072.txt",
    include_str "data/073.txt",
    include_str "data/074.txt",
    include_str "data/075.txt",
    include_str "data/076.txt",
    include_str "data/077.txt",
    include_str "data/078.txt",
    include_str "data/079.txt",
    include_str "data/080.txt",
    include_str "data/081.txt",
    include_str "data/082.txt",
    include_str "data/083.txt",
    include_str "data/084.txt",
    include_str "data/085.txt",
    include_str "data/086.txt",
    include_str "data/087.txt",
    include_str "data/088.txt",
    include_str "data/089.txt",
    include_str "data/090.txt",
    include_str "data/091.txt",
    include_str "data/092.txt",
    include_str "data/093.txt",
    include_str "data/094.txt",
    include_str "data/095.txt",
    include_str "data/096.txt",
    include_str "data/097.txt",
    include_str "data/098.txt",
    include_str "data/099.txt",
    include_str "data/100.txt",
    include_str "data/101.txt",
    include_str "data/102.txt",
    include_str "data/103.txt",
    include_str "data/104.txt",
    include_str "data/105.txt",
    include_str "data/106.txt" ]

private theorem verified02 : batch catalog 55 batchData02 = true := by native_decide

theorem extend02 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 55) : Certified G catalog 106 := by
  have result := h.extend verified02
  have countData : batchData02.length = 51 := rfl
  rw [countData] at result
  exact result

end Fair.Four
