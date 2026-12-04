import Binary57.OddLabelCounts
namespace Binary57.NineZero
open scoped Classical
set_option maxRecDepth 4096

 
def profiles : List (List ℕ) := [[0,3,3,3],[1,2,3,3],[1,2,2,4],[2,2,2,3]]

def intProfiles : List (List ℕ) :=
  (List.range 10).flatMap fun a=>
    (List.range (10-a)).flatMap fun b=>
      (List.range (10-a-b)).filterMap fun c=>
        let d:=9-a-b-c
        if 3≤a+b ∧ a≤b ∧ b≤c ∧ c≤d then some [a,b,c,d] else none

theorem integer_check : ∀ p∈intProfiles,p∈profiles := by decide +kernel

theorem label_sizes (a b c d:ℕ) (sum:a+b+c+d=9)
    (sorted:a≤b ∧ b≤c ∧ c≤d) (min3:3≤a+b) :
    [a,b,c,d]∈profiles := by
  apply integer_check
  unfold intProfiles
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_filterMap.mpr ⟨c,List.mem_range.mpr (by omega),?_⟩
  have r:9-a-b-c=d:=by omega
  rw [r]
  simp only [min3,sorted.1,sorted.2.1,sorted.2.2,and_self,ite_true]

end Binary57.NineZero
