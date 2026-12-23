"""Generate independent Lean modules, one per contiguous range of statements."""
from pathlib import Path
root=Path(__file__).resolve().parent
stops=[55,106,160,189,240,287,320,339,360,377,390,404,421,439,452,468,469,471,484]
def write(file,s):
    (root/(file+'.lean')).write_text(s,encoding='utf8')
def batch(i,l,h):
    inputs=',\n    '.join('include_str "data/%03d.txt"'%j for j in range(l+1,h+1))
    title = str(h) if l+1==h else f'{l+1}–{h}'
    write("Batch%02d"%i,f'''import Claims

/-! Check proof data for {title}. -/
namespace Fair.Four

private def batchData{i:02d} : List String :=
  [ {inputs} ]

private theorem verified{i:02d} : batch catalog {l} batchData{i:02d} = true := by native_decide

theorem extend{i:02d} {{G : Type}} [Fintype G] [DecidableEq G]
    (h : Certified G catalog {l}) : Certified G catalog {h} := by
  have result := h.extend verified{i:02d}
  have countData : batchData{i:02d}.length = {h-l} := rfl
  rw [countData] at result
  exact result

end Fair.Four
''')
def summary():
    imports='\n'.join(f'import Batch{i:02d}' for i in range(1,1+len(stops)))
    calls='\n  '.join(f'apply extend{i:02d}' for i in range(len(stops)-1,0,-1))
    write("Full",f'''{imports}

namespace Fair.Four

theorem checked_main (G : Type) [Fintype G] [DecidableEq G] : Certified G catalog 471 := by
  {calls}
  exact Certified.empty G catalog

theorem checked (G : Type) [Fintype G] [DecidableEq G] : Certified G catalog 484 :=
  extend19 (checked_main G)

end Fair.Four
''')
if __name__=='__main__':
    for i,h in enumerate(stops,1):batch(i,0 if i==1 else stops[i-2],h)
    summary()
