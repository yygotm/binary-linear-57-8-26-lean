import Binary57.CostCheck
namespace Binary57.Cost

 

abbrev Nodes := List (Nat × Nat)

def interp : Nodes → Nat → Nat
  | [], _ => 0
  | (x,d)::xs, q => (if q.testBit x then d else 0) ^^^ interp xs q

theorem interp_xor (ns : Nodes) (a b : Nat) :
    interp ns (a ^^^ b)=interp ns a ^^^ interp ns b := by
  induction ns with
  | nil => simp [interp]
  | cons v ns ih =>
    obtain ⟨x,d⟩ := v
    simp only [interp,Nat.testBit_xor,ih]
    cases a.testBit x <;> cases b.testBit x <;> simp [Nat.xor_assoc,Nat.xor_left_comm,Nat.xor_comm]

theorem interp_append (ns ms : Nodes) (q : Nat) : interp (ns++ms) q=interp ns q ^^^ interp ms q := by
  induction ns with
  | nil => simp [interp]
  | cons v ns ih =>
    obtain ⟨x,d⟩ := v
    simp [interp,ih,Nat.xor_assoc]

def spanMasks : List Nat → List Nat
  | [] => [0]
  | d::ds => let s := spanMasks ds; s ++ s.map (d ^^^ ·)

theorem interp_mem (ns : Nodes) (q : Nat) : interp ns q ∈ spanMasks (ns.map Prod.snd) := by
  induction ns with
  | nil => simp [interp,spanMasks]
  | cons v ns ih =>
    obtain ⟨x,d⟩ := v
    simp only [List.map_cons,spanMasks,List.mem_append,List.mem_map,interp]
    cases q.testBit x
    · left; simpa using ih
    · right; exact ⟨_,ih,rfl⟩

def truthMono (m : Nat) : Nat := ((List.range 64).filter (fun x => monomialAt x m)).foldr (fun x a => 2^x+a) 0

def quadMasks := (monomials 6 2).map truthMono

 

inductive QuadraticMask : Nat → Prop where
  | zero : QuadraticMask 0
  | add (m q : Nat) : m∈quadMasks → QuadraticMask q → QuadraticMask (m ^^^ q)

theorem reconstruction (ns : Nodes) (ones : ∀ m∈quadMasks,interp ns m=m)
    {q : Nat} (h : QuadraticMask q) : interp ns q=q := by
  induction h with
  | zero =>
    have e := interp_xor ns 0 0
    simpa using e
  | add m q hm _ ih => rw [interp_xor,ones _ hm,ih]

structure Scheme where
  forced : Nodes
  free : Nodes
  preset : Nat

def Scheme.image (s : Scheme) : List Nat :=
  (spanMasks (s.free.map Prod.snd)).map (s.preset ^^^ ·)

theorem scheme_complete (s : Scheme)
    (identity : quadMasks.all (fun m => interp (s.forced++s.free) m == m)=true)
    {q : Nat} (h : QuadraticMask q) (fixed : interp s.forced q=s.preset) : q ∈ s.image := by
  have eq := reconstruction _ (fun m hm => beq_iff_eq.mp ((List.all_eq_true.mp identity) m hm)) h
  rw [interp_append,fixed] at eq
  exact List.mem_map.mpr ⟨_,interp_mem s.free q,eq⟩

def countZeros (q : Nat) : Nat := ((List.range 64).filter (fun x => !q.testBit x)).length

def preliminary (n q : Nat) (w : Array Nat) : Nat :=
  ((List.range 64).map (fun z => if q.testBit z || (n==48 && z==0) then 0
    else if n=48 then w[z]!-3 else w[64+z]!-4)).sum

def viable (n q : Nat) (w : Array Nat) : Bool :=
  [16,24,28,36,40].contains (countZeros q) && preliminary n q w ≤ (if n=48 then 31 else 50)

theorem cover_implies_mem (s : Scheme) {n q : Nat} {w : Array Nat} {rows : List Nat}
    (covered : s.image.all (fun u => !viable n u w || rows.contains u)=true)
    (mem : q∈s.image) (useful : viable n q w=true) : q∈rows := by
  have h := List.all_eq_true.mp covered q mem
  simpa [useful] using h

end Binary57.Cost
