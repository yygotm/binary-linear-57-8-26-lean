import Binary57.OddBlockChecks
namespace Binary57.EightOdd
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

 

structure LabelCounts where
  a:ℕ
  b:ℕ
  c:ℕ
  deriving DecidableEq

def LabelCounts.total (n:LabelCounts):ℕ:=n.a+n.b+n.c
def LabelCounts.balanced (n:LabelCounts):Prop:=n.a%2=n.b%2 ∧ n.b%2=n.c%2
instance (n:LabelCounts):Decidable n.balanced:=by unfold LabelCounts.balanced; infer_instance
def LabelCounts.occurs (n:LabelCounts):ℕ:=(if 0<n.a then 1 else 0)+(if 0<n.b then 1 else 0)+(if 0<n.c then 1 else 0)
def LabelCounts.combine (n m:LabelCounts):LabelCounts:=⟨n.a+m.a,n.b+m.b,n.c+m.c⟩
def LabelCounts.switch (n:LabelCounts) (p:Fin 6):LabelCounts:=
  if p=0 then n else if p=1 then ⟨n.b,n.a,n.c⟩ else if p=2 then ⟨n.c,n.b,n.a⟩
  else if p=3 then ⟨n.a,n.c,n.b⟩ else if p=4 then ⟨n.b,n.c,n.a⟩ else ⟨n.c,n.a,n.b⟩

def oddPatterns : List (LabelCounts × LabelCounts) := [
  (⟨0,0,0⟩,⟨2,2,0⟩),(⟨2,0,0⟩,⟨0,2,0⟩),(⟨2,0,0⟩,⟨2,2,0⟩),
  (⟨1,1,1⟩,⟨3,1,1⟩),(⟨2,0,0⟩,⟨0,4,0⟩)]

def validTotals (n:LabelCounts):Prop:=
  n.a%2=0 ∧ n.b%2=0 ∧ n.c%2=0 ∧ 2≤n.occurs ∧
    ((n.a+n.c)/2%2=1 ∨ (n.b+n.c)/2%2=1)
instance (n:LabelCounts):Decidable (validTotals n):=by
  unfold validTotals LabelCounts.occurs
  infer_instance

def countCandidates (length:ℕ):List LabelCounts:=
  ((List.range (length+1)).flatMap fun a=>
    (List.range (length+1-a)).flatMap fun b=>
      (List.range (length+1-a-b)).map fun c=>(⟨a,b,c⟩:LabelCounts)).filter LabelCounts.balanced

theorem countCandidates_complete (n:LabelCounts) (N:ℕ)
    (tot:n.total≤N) (bal:n.balanced):n∈countCandidates N := by
  cases n with
  | mk a b c =>
    change a+b+c≤N at tot
    unfold countCandidates
    refine List.mem_filter.mpr ⟨?_,decide_eq_true bal⟩
    refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
    exact List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩

instance : BEq LabelCounts:=⟨fun a b=>decide (a=b)⟩
instance : LawfulBEq LabelCounts where
  eq_of_beq h:=of_decide_eq_true h
  rfl:=decide_eq_true rfl

def admitsCounts (n m:LabelCounts):Bool:=
  !(decide (validTotals (n.combine m))) ||
  ((List.finRange 6).any (fun p=>oddPatterns.contains (n.switch p,m.switch p)))

theorem oddCountsCheck :
    ((countCandidates 3).all (fun n=>(countCandidates 5).all (admitsCounts n)))=true := by decide +kernel

theorem label_counts (n m:LabelCounts) (t:n.total≤3) (s:m.total≤5)
    (hb:n.balanced) (hc:m.balanced) (h:validTotals (n.combine m)):
    ∃ p:Fin 6,(n.switch p,m.switch p)∈oddPatterns := by
  have f:=List.all_eq_true.mp oddCountsCheck n (countCandidates_complete n 3 t hb)
  have g:=List.all_eq_true.mp f m (countCandidates_complete m 5 s hc)
  simp only [admitsCounts,decide_eq_true h,Bool.not_true,Bool.false_or] at g
  obtain ⟨p,_,e⟩:=List.any_eq_true.mp g
  exact ⟨p,List.contains_iff_mem.mp e⟩

end Binary57.EightOdd
