import EFX4.Certified

namespace Fair.Four

def catalog := Read.parse Read.catalog (include_str "data/claims.txt")
theorem count : catalog.size = 484 := by native_decide

end Fair.Four
