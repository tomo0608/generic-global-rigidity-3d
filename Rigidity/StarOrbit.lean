import Rigidity.StarSigns
namespace Rigidity.Star

def reps : Fin 6 → Fin 5 → Fin 4 :=
  ![![0,0,0,0,0],![0,0,0,0,1],![0,0,0,1,1],![0,0,0,1,2],![0,0,1,1,2],![0,0,1,2,3]]

def representative (r : Fin 6) : Pattern := fun i k =>
  ![false,decide (2 ≤ reps r i),decide ((reps r i).val % 2 = 1)] k

def normal (s : Pattern) : Pattern := fun i k =>
  xor (xor (s i k) (s i 0)) (xor (s 0 k) (s 0 0))

def covered (s : Pattern) : Prop :=
  ∃ (r : Fin 6) (p : Equiv.Perm (Fin 5)) (q : Equiv.Perm (Fin 3)),
    s = normal (fun i k => representative r (p i) (q k))

lemma checkOrbit (s : Pattern) (r : Fin 6) (p : Fin 5 → Fin 5) (q : Fin 3 → Fin 3)
    (hp : ∀ i j, p i = p j → i = j) (hq : ∀ i j, q i = q j → i = j)
    (he : ∀ i k, s i k = normal (fun a b => representative r (p a) (q b)) i k) :
    covered s := by
  exact ⟨r,Equiv.ofBijective p (Finite.injective_iff_bijective.mp (fun i j => hp i j)),
    Equiv.ofBijective q (Finite.injective_iff_bijective.mp (fun i j => hq i j)),
    funext fun i => funext (he i)⟩

def bits (a b c d e f g h : Bool) : Pattern :=
  ![![false,false,false],![false,a,b],![false,c,d],![false,e,f],![false,g,h]]

set_option maxHeartbeats 2000000 in
private theorem orbit0 (e f g h : Bool) : covered (bits false false false false e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 0 ![4,3,2,1,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 1 ![3,2,1,0,4] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 1 ![3,2,1,0,4] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 1 ![3,2,1,0,4] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 1 ![3,2,1,4,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,1,0,4,3] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,0,4,3] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,0,4,3] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 1 ![3,2,1,4,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,0,4,3] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,1,0,4,3] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,0,4,3] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 1 ![3,2,1,4,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,0,4,3] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,0,4,3] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,1,0,4,3] ![2,1,0] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit1 (e f g h : Bool) : covered (bits false false false true e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 1 ![3,2,4,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,1,4,0,3] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,0,3] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,0,3] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,1,4,3,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,3,2,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,0,4] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,0,4] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,3,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,4,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,4,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,0,4,3,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,3,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,4,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,0,4,3,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,4,1,0] ![2,1,0] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit2 (e f g h : Bool) : covered (bits false false true false e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 1 ![3,2,4,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,0,3] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,1,4,0,3] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,0,3] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,3,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,4,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,4,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,0,4,3,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,1,4,3,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,0,4] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,3,2,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,0,4] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,3,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,0,4,3,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,4,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,4,1,0] ![2,0,1] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit3 (e f g h : Bool) : covered (bits false false true true e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 1 ![3,2,4,1,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,0,3] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,0,3] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,1,4,0,3] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,3,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,4,1,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,0,4,3,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,4,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,1,4,3,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,0,4,3,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,4,1,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,4,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,1,4,3,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,0,4] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,2,1,0,4] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,3,2,1,0] ![2,1,0] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit4 (e f g h : Bool) : covered (bits false true false false e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 1 ![3,4,2,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,4,1,0,3] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,0,3] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,0,3] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,4,1,3,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,2,3,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,0,4] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,0,4] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,3,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,4,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,2,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,0,3,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,3,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,4,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,0,3,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,2,1,0] ![2,1,0] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit5 (e f g h : Bool) : covered (bits false true false true e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 2 ![2,4,3,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,2,1,3,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,2,4] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,2,4] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,2,1,0,3] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 1 ![4,3,2,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,0,3] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,0,3] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,4,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,3,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,2,1,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,0,3,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,4,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,3,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,0,3,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,2,1,0] ![1,2,0] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit6 (e f g h : Bool) : covered (bits false true true false e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 3 ![2,4,3,1,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,2,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,2,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,0,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,0,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,3,1,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,2,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,0,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,0,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,0,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,3,2,1,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,0,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,2,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,2,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,2,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,2,1,0] ![0,1,2] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit7 (e f g h : Bool) : covered (bits false true true true e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 3 ![2,4,3,1,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,2,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,0,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,2,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,0,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,3,1,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,0,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,2,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,2,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,2,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,2,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,2,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,0,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,0,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,0,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,3,2,1,0] ![1,2,0] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit8 (e f g h : Bool) : covered (bits true false false false e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 1 ![3,4,2,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,0,3] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,4,1,0,3] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,0,3] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,3,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,2,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,4,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,0,3,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,4,1,3,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,0,4] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,2,3,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,0,4] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,3,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,0,3,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,4,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,2,1,0] ![2,0,1] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit9 (e f g h : Bool) : covered (bits true false false true e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 3 ![2,4,3,1,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,2,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,2,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,0,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,0,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,3,2,1,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,0,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,0,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,0,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,2,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,3,1,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,0,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,2,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,2,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,2,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,2,1,0] ![0,2,1] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit10 (e f g h : Bool) : covered (bits true false true false e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 2 ![2,4,3,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,2,4] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,2,1,3,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,2,4] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,4,2] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,2,1,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,3,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,0,3,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,2,1,0,3] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,0,3] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 1 ![4,3,2,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,0,3] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,4,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,0,3,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,3,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,2,1,0] ![1,0,2] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit11 (e f g h : Bool) : covered (bits true false true true e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 3 ![2,4,3,1,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,0,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,2,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,2,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,2,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,2,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,2,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,2,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,0,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,0,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,3,1,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,2,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,0,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,0,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,0,2] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,3,2,1,0] ![1,0,2] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit12 (e f g h : Bool) : covered (bits true true false false e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 1 ![3,4,2,1,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,0,3] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,0,3] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,4,1,0,3] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,3,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,2,1,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,0,3,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,4,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![2,4,1,3,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,0,3,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,2,1,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,4,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![2,4,1,3,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,0,4] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,2,0,4] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,2,3,1,0] ![2,1,0] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit13 (e f g h : Bool) : covered (bits true true false true e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 3 ![2,4,3,1,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,2,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,0,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,2,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,0,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,3,2,1,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,0,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,0,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,2,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,2,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,2,1,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,2,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,0,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,2,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,0,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,3,1,0] ![1,2,0] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit14 (e f g h : Bool) : covered (bits true true true false e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 3 ![2,4,3,1,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,0,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,2,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,2,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![1,4,3,2,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,2,1,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,2,0] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,2,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,4,1,0,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,3,1,0,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,3,2,1,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,0,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,4,0,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,3,0,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,1,2,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,3,1,0] ![1,0,2] (by decide) (by decide) (by decide)
set_option maxHeartbeats 2000000 in
private theorem orbit15 (e f g h : Bool) : covered (bits true true true true e f g h) := by
  cases e <;> cases f <;> cases g <;> cases h
  · exact checkOrbit _ 2 ![2,4,3,1,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,2,4] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,2,4] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,2,1,3,0] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,4,2] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,2,1,0] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,0,3,2] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,3,0] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![3,1,0,4,2] ![2,0,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 5 ![4,1,0,3,2] ![0,2,1] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 4 ![4,3,2,1,0] ![0,1,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,3,0] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 2 ![4,2,1,0,3] ![2,1,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,0,3] ![1,2,0] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 3 ![4,2,1,0,3] ![1,0,2] (by decide) (by decide) (by decide)
  · exact checkOrbit _ 1 ![4,3,2,1,0] ![2,1,0] (by decide) (by decide) (by decide)
theorem bits_covered (a b c d e f g h : Bool) : covered (bits a b c d e f g h) := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact orbit0 e f g h
  · exact orbit1 e f g h
  · exact orbit2 e f g h
  · exact orbit3 e f g h
  · exact orbit4 e f g h
  · exact orbit5 e f g h
  · exact orbit6 e f g h
  · exact orbit7 e f g h
  · exact orbit8 e f g h
  · exact orbit9 e f g h
  · exact orbit10 e f g h
  · exact orbit11 e f g h
  · exact orbit12 e f g h
  · exact orbit13 e f g h
  · exact orbit14 e f g h
  · exact orbit15 e f g h

theorem normal_covered (s : Pattern) : covered (normal s) := by
  let t := normal s
  have h : normal s = bits (t 1 1) (t 1 2) (t 2 1) (t 2 2)
      (t 3 1) (t 3 2) (t 4 1) (t 4 2) := by
    funext i k
    fin_cases i <;> fin_cases k <;> first | rfl | simp [normal,bits]
  rw [h]
  exact bits_covered .. 

theorem six_orbits (s : Pattern) :
    ∃ (r : Fin 6) (p : Equiv.Perm (Fin 5)) (q : Equiv.Perm (Fin 3))
      (u : Fin 5 → Bool) (v : Fin 3 → Bool),
      ∀ i k, s i k = xor (u i) (xor (v k) (representative r (p i) (q k))) := by
  obtain ⟨r,p,q,h⟩ := normal_covered s
  let t : Pattern := fun i k => representative r (p i) (q k)
  refine ⟨r,p,q,fun i => xor (s i 0) (t i 0),
    fun k => xor (xor (s 0 k) (s 0 0)) (xor (t 0 k) (t 0 0)),?_⟩
  intro i k
  have he : normal s i k = normal t i k := congrFun (congrFun h i) k
  have aux : ∀ a b c d e f g l : Bool,
      xor (xor a b) (xor c d) = xor (xor e f) (xor g l) →
      a = xor (xor b f) (xor (xor (xor c d) (xor g l)) e) := by decide
  exact aux (s i k) (s i 0) (s 0 k) (s 0 0) (t i k) (t i 0) (t 0 k) (t 0 0) he
end Rigidity.Star
