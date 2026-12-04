import Binary57.RamseyEightModel
import Binary57.FrameEightCapacity
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic RamseyEight
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
variable {C : BinaryCode 57}
private theorem axis_edges (a b c d : V) (i j : Fin 4) (ij : i≠j) :
    let r := Pattern.independent a b c d
    let s := ![a,b,c,d]
    (s i,s j)∈r.edges ∨ (s j,s i)∈r.edges := by
  fin_cases i <;> fin_cases j <;> simp_all [Pattern.edges]

 

theorem eight_pattern_law (hk : rank C=8) (hd : HasMinDistanceAtLeast C 26) (ev : ∀ x:C,2∣wt x.val)
    (hf : full C) (hi : Function.Injective (column C)) (ell : delta C=120)
    (hr : Module.finrank F (radical C)=0) (k : (nonsing C).card=8)
    (v : V→C) (inj : Function.Injective v) (good : ∀ i,v i∈goods C) (no : ¬Nonempty (StarFrame C))
    (r : Pattern) (nd : r.vertices.Nodup) :
    r.holds (fun i j=>decide (dot (v i).val (v j).val=0)) := by
  by_contra miss
  have forbidden (i j:V) (m:(i,j)∈r.edges) :
      decide (dot (v i).val (v j).val=0) ≠ r.sign := fun h=>miss ⟨(i,j),m,h⟩
  have edge (i j:V) (m:(i,j)∈r.edges) (s:r.sign=false) : dot (v i).val (v j).val=0 := by
    have z:=forbidden i j m; rw [s] at z; simpa using z
  have tri (a b c:V) (ab:a≠b) (ac:a≠c) (bc:b≠c)
      (p:dot (v a).val (v b).val=0) (q:dot (v a).val (v c).val=0) (t:dot (v b).val (v c).val=0) : False :=
    triangle_contra hk hd ev hi hr _ _ _ (in_goods (good a)) (in_goods (good b)) (in_goods (good c))
      (inj.ne ab) (inj.ne ac) (inj.ne bc) p q t
  cases r with
  | triangle a b c =>
    simp [Pattern.vertices] at nd
    exact tri a b c nd.1.1 nd.1.2 nd.2 (edge _ _ (by simp [Pattern.edges]) rfl)
      (edge _ _ (by simp [Pattern.edges]) rfl) (edge _ _ (by simp [Pattern.edges]) rfl)
  | square a b c d =>
    simp [Pattern.vertices] at nd
    have ab:=edge a b (by simp [Pattern.edges]) rfl
    have bc:=edge b c (by simp [Pattern.edges]) rfl
    have cd:=edge c d (by simp [Pattern.edges]) rfl
    have da:=edge d a (by simp [Pattern.edges]) rfl
    rcases Binary60.Low.bitCases (dot (v a).val (v c).val) with ac|ac
    · exact tri a b c nd.1.1 nd.1.2.1 nd.2.1.1 ab ac bc
    · let S : Finset C := {v b,v d}
      have cut (x:C) (m:x∈S) : x=v b ∨ x=v d := by simpa [S] using m
      have inside : S⊆goods C := by intro x m; rcases cut x m with z|z <;> rw [z] <;> apply good
      have leftZero (x:C) (m:x∈S) : dot x.val (v a).val=0 := by
        rcases cut x m with z|z
        · rw [z,dot_comm]; exact ab
        · simpa [z] using da
      have rightZero (x:C) (m:x∈S) : dot x.val (v c).val=0 := by
        rcases cut x m with z|z
        · simpa [z] using bc
        · rw [z,dot_comm]; exact cd
      have cap:=common_good_bound hk hd ev hf hi ell hr (good a) (good c) ac S inside leftZero rightZero
      have two : S.card=2 := by simp [S,inj.ne nd.2.1.2]
      omega
  | independent a b c d =>
    let s : Fin 4→V := ![a,b,c,d]
    have hit (i j:V) (m:(i,j)∈(Pattern.independent a b c d).edges) : dot (v i).val (v j).val=1 := by
      apply (Binary60.Low.bitCases _).resolve_left
      intro z; exact forbidden _ _ m (by simp [z,Pattern.sign])
    apply no
    refine ⟨⟨fun i=>v (s i),fun i=>good _,fun i j=>?_⟩⟩
    split_ifs with eq
    · subst j; exact Symplectic.alternating ev _
    · rcases axis_edges a b c d i j eq with m|m
      · exact hit _ _ m
      · exact (dot_comm _ _).trans (hit _ _ m)
end Binary57.Marks
