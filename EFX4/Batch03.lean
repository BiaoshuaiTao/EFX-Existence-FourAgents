import EFX4.Claims

/-! Check proof data for 107–160. -/
namespace Fair.Four

private def batchData03 : List String :=
  [ include_str "data/107.txt",
    include_str "data/108.txt",
    include_str "data/109.txt",
    include_str "data/110.txt",
    include_str "data/111.txt",
    include_str "data/112.txt",
    include_str "data/113.txt",
    include_str "data/114.txt",
    include_str "data/115.txt",
    include_str "data/116.txt",
    include_str "data/117.txt",
    include_str "data/118.txt",
    include_str "data/119.txt",
    include_str "data/120.txt",
    include_str "data/121.txt",
    include_str "data/122.txt",
    include_str "data/123.txt",
    include_str "data/124.txt",
    include_str "data/125.txt",
    include_str "data/126.txt",
    include_str "data/127.txt",
    include_str "data/128.txt",
    include_str "data/129.txt",
    include_str "data/130.txt",
    include_str "data/131.txt",
    include_str "data/132.txt",
    include_str "data/133.txt",
    include_str "data/134.txt",
    include_str "data/135.txt",
    include_str "data/136.txt",
    include_str "data/137.txt",
    include_str "data/138.txt",
    include_str "data/139.txt",
    include_str "data/140.txt",
    include_str "data/141.txt",
    include_str "data/142.txt",
    include_str "data/143.txt",
    include_str "data/144.txt",
    include_str "data/145.txt",
    include_str "data/146.txt",
    include_str "data/147.txt",
    include_str "data/148.txt",
    include_str "data/149.txt",
    include_str "data/150.txt",
    include_str "data/151.txt",
    include_str "data/152.txt",
    include_str "data/153.txt",
    include_str "data/154.txt",
    include_str "data/155.txt",
    include_str "data/156.txt",
    include_str "data/157.txt",
    include_str "data/158.txt",
    include_str "data/159.txt",
    include_str "data/160.txt" ]

private theorem verified03 : batch catalog 106 batchData03 = true := by native_decide

theorem extend03 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 106) : Certified G catalog 160 := by
  have result := h.extend verified03
  have countData : batchData03.length = 54 := rfl
  rw [countData] at result
  exact result

end Fair.Four
