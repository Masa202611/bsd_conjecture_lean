module

public import Mathlib.Data.Nat.Prime.Defs

/-! A concrete lookup table. The kernel checks the arithmetic for every
prime through 881. Its geometric interpretation is a separate theorem. -/

@[expose] public section
namespace BSD.Curve501029A1

def collect (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i s => s + f i) n

def keyX (p x : ℕ) : ℕ := (x*x*x + x*x + (p-72%p)*x + 210) % p

def keyY (p y : ℕ) : ℕ := (y*y + y) % p

def count (p : ℕ) : ℕ :=
  let B := 1048576
  let a := collect (fun x => B ^ keyX p x) p
  let b := collect (fun y => B ^ (p-1-keyY p y)) p
  a * b / B^(p-1) % B

def rows : List (ℕ × ℕ) :=
  [(2,4), (3,5), (5,8), (7,12), (11,15), (13,18), (17,23),
    (19,25), (23,31), (29,35), (31,38), (37,42), (41,39), (43,47),
    (47,54), (53,63), (59,55), (61,56), (67,81), (71,83), (73,67),
    (79,84), (83,100), (89,89), (97,102), (101,113), (103,97), (107,119),
    (109,119), (113,119), (127,123), (131,143), (137,157), (139,149), (149,155),
    (151,152), (157,168), (163,159), (167,184), (173,183), (179,167), (181,189),
    (191,178), (193,214), (197,217), (199,189), (211,229), (223,223), (227,239),
    (229,249), (233,257), (239,258), (241,230), (251,233), (257,242), (263,263),
    (269,283), (271,261), (277,259), (281,287), (283,311), (293,316), (307,315),
    (311,332), (313,297), (317,352), (331,361), (337,359), (347,331), (349,324),
    (353,362), (359,393), (367,367), (373,363), (379,375), (383,404), (389,389),
    (397,379), (401,392), (409,411), (419,415), (421,425), (431,410), (433,422),
    (439,454), (443,461), (449,446), (457,470), (461,485), (463,431), (467,489),
    (479,487), (487,494), (491,493), (499,488), (503,491), (509,524), (521,541),
    (523,539), (541,512), (547,524), (557,599), (563,548), (569,579), (571,561),
    (577,591), (587,623), (593,629), (599,611), (601,631), (607,639), (613,647),
    (617,604), (619,629), (631,623), (641,611), (643,662), (647,690), (653,614),
    (659,621), (661,684), (673,659), (677,628), (683,691), (691,655), (701,663),
    (709,719), (719,706), (727,675), (733,745), (739,696), (743,725), (751,759),
    (757,759), (761,746), (769,755), (773,787), (787,809), (797,779), (809,765),
    (811,821), (821,829), (823,781), (827,782), (829,875), (839,830), (853,834),
    (857,836), (859,863), (863,847), (877,893), (881,914)]

def lookupCount (p : ℕ) : ℕ := (rows.lookup p).getD 0

def traceTable (p : ℕ) : ℤ := (p : ℤ) - lookupCount p

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

private def keep (n : ℕ) : Bool :=
  decide (2 ≤ n) && [2,3,5,7,11,13,17,19,23,29].all
    (fun d => n == d || n % d != 0)

private theorem covered : (List.range 882).filter keep = rows.map Prod.fst := by
  decide +kernel

private theorem lookup_mem (p : ℕ) (l : List (ℕ × ℕ)) (h : p ∈ l.map Prod.fst) :
    (p, (l.lookup p).getD 0) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨q,n⟩ := x
    by_cases he : p = q
    · subst q; simp [List.lookup]
    · simp only [List.map_cons, List.mem_cons, he, false_or] at h
      have hbe : (p == q) = false := by simp [he]
      exact List.mem_cons_of_mem _ (by simpa [List.lookup, hbe] using ih h)

private theorem prime_mem (p : ℕ) (hp : p.Prime) (hle : p ≤ 881) :
    (p, lookupCount p) ∈ rows := by
  apply lookup_mem
  rw [← covered, List.mem_filter, List.mem_range]
  refine ⟨Nat.lt_succ_of_le hle, ?_⟩
  rw [keep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  intro d hd
  have hd' : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  by_cases he : p = d
  · simp [he]
  have hn : p % d ≠ 0 := fun hz =>
    he ((Nat.dvd_prime_two_le hp hd').mp (Nat.dvd_of_mod_eq_zero hz)).symm
  simp [hn]

private def Valid (l : List (ℕ × ℕ)) : Prop :=
  ∀ t ∈ l, count t.1 = t.2

private theorem checkRow {p n : ℕ} {l : List (ℕ × ℕ)}
    (h : count p = n) (rest : Valid l) : Valid ((p,n) :: l) := by
  intro t ht
  rcases List.mem_cons.mp ht with he | ht
  · subst t; exact h
  exact rest t ht

private theorem row2 : count 2 = 4 := by decide +kernel
private theorem row3 : count 3 = 5 := by decide +kernel
private theorem row5 : count 5 = 8 := by decide +kernel
private theorem row7 : count 7 = 12 := by decide +kernel
private theorem row11 : count 11 = 15 := by decide +kernel
private theorem row13 : count 13 = 18 := by decide +kernel
private theorem row17 : count 17 = 23 := by decide +kernel
private theorem row19 : count 19 = 25 := by decide +kernel
private theorem row23 : count 23 = 31 := by decide +kernel
private theorem row29 : count 29 = 35 := by decide +kernel
private theorem row31 : count 31 = 38 := by decide +kernel
private theorem row37 : count 37 = 42 := by decide +kernel
private theorem row41 : count 41 = 39 := by decide +kernel
private theorem row43 : count 43 = 47 := by decide +kernel
private theorem row47 : count 47 = 54 := by decide +kernel
private theorem row53 : count 53 = 63 := by decide +kernel
private theorem row59 : count 59 = 55 := by decide +kernel
private theorem row61 : count 61 = 56 := by decide +kernel
private theorem row67 : count 67 = 81 := by decide +kernel
private theorem row71 : count 71 = 83 := by decide +kernel
private theorem row73 : count 73 = 67 := by decide +kernel
private theorem row79 : count 79 = 84 := by decide +kernel
private theorem row83 : count 83 = 100 := by decide +kernel
private theorem row89 : count 89 = 89 := by decide +kernel
private theorem row97 : count 97 = 102 := by decide +kernel
private theorem row101 : count 101 = 113 := by decide +kernel
private theorem row103 : count 103 = 97 := by decide +kernel
private theorem row107 : count 107 = 119 := by decide +kernel
private theorem row109 : count 109 = 119 := by decide +kernel
private theorem row113 : count 113 = 119 := by decide +kernel
private theorem row127 : count 127 = 123 := by decide +kernel
private theorem row131 : count 131 = 143 := by decide +kernel
private theorem row137 : count 137 = 157 := by decide +kernel
private theorem row139 : count 139 = 149 := by decide +kernel
private theorem row149 : count 149 = 155 := by decide +kernel
private theorem row151 : count 151 = 152 := by decide +kernel
private theorem row157 : count 157 = 168 := by decide +kernel
private theorem row163 : count 163 = 159 := by decide +kernel
private theorem row167 : count 167 = 184 := by decide +kernel
private theorem row173 : count 173 = 183 := by decide +kernel
private theorem row179 : count 179 = 167 := by decide +kernel
private theorem row181 : count 181 = 189 := by decide +kernel
private theorem row191 : count 191 = 178 := by decide +kernel
private theorem row193 : count 193 = 214 := by decide +kernel
private theorem row197 : count 197 = 217 := by decide +kernel
private theorem row199 : count 199 = 189 := by decide +kernel
private theorem row211 : count 211 = 229 := by decide +kernel
private theorem row223 : count 223 = 223 := by decide +kernel
private theorem row227 : count 227 = 239 := by decide +kernel
private theorem row229 : count 229 = 249 := by decide +kernel
private theorem row233 : count 233 = 257 := by decide +kernel
private theorem row239 : count 239 = 258 := by decide +kernel
private theorem row241 : count 241 = 230 := by decide +kernel
private theorem row251 : count 251 = 233 := by decide +kernel
private theorem row257 : count 257 = 242 := by decide +kernel
private theorem row263 : count 263 = 263 := by decide +kernel
private theorem row269 : count 269 = 283 := by decide +kernel
private theorem row271 : count 271 = 261 := by decide +kernel
private theorem row277 : count 277 = 259 := by decide +kernel
private theorem row281 : count 281 = 287 := by decide +kernel
private theorem row283 : count 283 = 311 := by decide +kernel
private theorem row293 : count 293 = 316 := by decide +kernel
private theorem row307 : count 307 = 315 := by decide +kernel
private theorem row311 : count 311 = 332 := by decide +kernel
private theorem row313 : count 313 = 297 := by decide +kernel
private theorem row317 : count 317 = 352 := by decide +kernel
private theorem row331 : count 331 = 361 := by decide +kernel
private theorem row337 : count 337 = 359 := by decide +kernel
private theorem row347 : count 347 = 331 := by decide +kernel
private theorem row349 : count 349 = 324 := by decide +kernel
private theorem row353 : count 353 = 362 := by decide +kernel
private theorem row359 : count 359 = 393 := by decide +kernel
private theorem row367 : count 367 = 367 := by decide +kernel
private theorem row373 : count 373 = 363 := by decide +kernel
private theorem row379 : count 379 = 375 := by decide +kernel
private theorem row383 : count 383 = 404 := by decide +kernel
private theorem row389 : count 389 = 389 := by decide +kernel
private theorem row397 : count 397 = 379 := by decide +kernel
private theorem row401 : count 401 = 392 := by decide +kernel
private theorem row409 : count 409 = 411 := by decide +kernel
private theorem row419 : count 419 = 415 := by decide +kernel
private theorem row421 : count 421 = 425 := by decide +kernel
private theorem row431 : count 431 = 410 := by decide +kernel
private theorem row433 : count 433 = 422 := by decide +kernel
private theorem row439 : count 439 = 454 := by decide +kernel
private theorem row443 : count 443 = 461 := by decide +kernel
private theorem row449 : count 449 = 446 := by decide +kernel
private theorem row457 : count 457 = 470 := by decide +kernel
private theorem row461 : count 461 = 485 := by decide +kernel
private theorem row463 : count 463 = 431 := by decide +kernel
private theorem row467 : count 467 = 489 := by decide +kernel
private theorem row479 : count 479 = 487 := by decide +kernel
private theorem row487 : count 487 = 494 := by decide +kernel
private theorem row491 : count 491 = 493 := by decide +kernel
private theorem row499 : count 499 = 488 := by decide +kernel
private theorem row503 : count 503 = 491 := by decide +kernel
private theorem row509 : count 509 = 524 := by decide +kernel
private theorem row521 : count 521 = 541 := by decide +kernel
private theorem row523 : count 523 = 539 := by decide +kernel
private theorem row541 : count 541 = 512 := by decide +kernel
private theorem row547 : count 547 = 524 := by decide +kernel
private theorem row557 : count 557 = 599 := by decide +kernel
private theorem row563 : count 563 = 548 := by decide +kernel
private theorem row569 : count 569 = 579 := by decide +kernel
private theorem row571 : count 571 = 561 := by decide +kernel
private theorem row577 : count 577 = 591 := by decide +kernel
private theorem row587 : count 587 = 623 := by decide +kernel
private theorem row593 : count 593 = 629 := by decide +kernel
private theorem row599 : count 599 = 611 := by decide +kernel
private theorem row601 : count 601 = 631 := by decide +kernel
private theorem row607 : count 607 = 639 := by decide +kernel
private theorem row613 : count 613 = 647 := by decide +kernel
private theorem row617 : count 617 = 604 := by decide +kernel
private theorem row619 : count 619 = 629 := by decide +kernel
private theorem row631 : count 631 = 623 := by decide +kernel
private theorem row641 : count 641 = 611 := by decide +kernel
private theorem row643 : count 643 = 662 := by decide +kernel
private theorem row647 : count 647 = 690 := by decide +kernel
private theorem row653 : count 653 = 614 := by decide +kernel
private theorem row659 : count 659 = 621 := by decide +kernel
private theorem row661 : count 661 = 684 := by decide +kernel
private theorem row673 : count 673 = 659 := by decide +kernel
private theorem row677 : count 677 = 628 := by decide +kernel
private theorem row683 : count 683 = 691 := by decide +kernel
private theorem row691 : count 691 = 655 := by decide +kernel
private theorem row701 : count 701 = 663 := by decide +kernel
private theorem row709 : count 709 = 719 := by decide +kernel
private theorem row719 : count 719 = 706 := by decide +kernel
private theorem row727 : count 727 = 675 := by decide +kernel
private theorem row733 : count 733 = 745 := by decide +kernel
private theorem row739 : count 739 = 696 := by decide +kernel
private theorem row743 : count 743 = 725 := by decide +kernel
private theorem row751 : count 751 = 759 := by decide +kernel
private theorem row757 : count 757 = 759 := by decide +kernel
private theorem row761 : count 761 = 746 := by decide +kernel
private theorem row769 : count 769 = 755 := by decide +kernel
private theorem row773 : count 773 = 787 := by decide +kernel
private theorem row787 : count 787 = 809 := by decide +kernel
private theorem row797 : count 797 = 779 := by decide +kernel
private theorem row809 : count 809 = 765 := by decide +kernel
private theorem row811 : count 811 = 821 := by decide +kernel
private theorem row821 : count 821 = 829 := by decide +kernel
private theorem row823 : count 823 = 781 := by decide +kernel
private theorem row827 : count 827 = 782 := by decide +kernel
private theorem row829 : count 829 = 875 := by decide +kernel
private theorem row839 : count 839 = 830 := by decide +kernel
private theorem row853 : count 853 = 834 := by decide +kernel
private theorem row857 : count 857 = 836 := by decide +kernel
private theorem row859 : count 859 = 863 := by decide +kernel
private theorem row863 : count 863 = 847 := by decide +kernel
private theorem row877 : count 877 = 893 := by decide +kernel
private theorem row881 : count 881 = 914 := by decide +kernel

private theorem all_rows : Valid rows := by
  unfold rows
  refine checkRow row2 ?_
  refine checkRow row3 ?_
  refine checkRow row5 ?_
  refine checkRow row7 ?_
  refine checkRow row11 ?_
  refine checkRow row13 ?_
  refine checkRow row17 ?_
  refine checkRow row19 ?_
  refine checkRow row23 ?_
  refine checkRow row29 ?_
  refine checkRow row31 ?_
  refine checkRow row37 ?_
  refine checkRow row41 ?_
  refine checkRow row43 ?_
  refine checkRow row47 ?_
  refine checkRow row53 ?_
  refine checkRow row59 ?_
  refine checkRow row61 ?_
  refine checkRow row67 ?_
  refine checkRow row71 ?_
  refine checkRow row73 ?_
  refine checkRow row79 ?_
  refine checkRow row83 ?_
  refine checkRow row89 ?_
  refine checkRow row97 ?_
  refine checkRow row101 ?_
  refine checkRow row103 ?_
  refine checkRow row107 ?_
  refine checkRow row109 ?_
  refine checkRow row113 ?_
  refine checkRow row127 ?_
  refine checkRow row131 ?_
  refine checkRow row137 ?_
  refine checkRow row139 ?_
  refine checkRow row149 ?_
  refine checkRow row151 ?_
  refine checkRow row157 ?_
  refine checkRow row163 ?_
  refine checkRow row167 ?_
  refine checkRow row173 ?_
  refine checkRow row179 ?_
  refine checkRow row181 ?_
  refine checkRow row191 ?_
  refine checkRow row193 ?_
  refine checkRow row197 ?_
  refine checkRow row199 ?_
  refine checkRow row211 ?_
  refine checkRow row223 ?_
  refine checkRow row227 ?_
  refine checkRow row229 ?_
  refine checkRow row233 ?_
  refine checkRow row239 ?_
  refine checkRow row241 ?_
  refine checkRow row251 ?_
  refine checkRow row257 ?_
  refine checkRow row263 ?_
  refine checkRow row269 ?_
  refine checkRow row271 ?_
  refine checkRow row277 ?_
  refine checkRow row281 ?_
  refine checkRow row283 ?_
  refine checkRow row293 ?_
  refine checkRow row307 ?_
  refine checkRow row311 ?_
  refine checkRow row313 ?_
  refine checkRow row317 ?_
  refine checkRow row331 ?_
  refine checkRow row337 ?_
  refine checkRow row347 ?_
  refine checkRow row349 ?_
  refine checkRow row353 ?_
  refine checkRow row359 ?_
  refine checkRow row367 ?_
  refine checkRow row373 ?_
  refine checkRow row379 ?_
  refine checkRow row383 ?_
  refine checkRow row389 ?_
  refine checkRow row397 ?_
  refine checkRow row401 ?_
  refine checkRow row409 ?_
  refine checkRow row419 ?_
  refine checkRow row421 ?_
  refine checkRow row431 ?_
  refine checkRow row433 ?_
  refine checkRow row439 ?_
  refine checkRow row443 ?_
  refine checkRow row449 ?_
  refine checkRow row457 ?_
  refine checkRow row461 ?_
  refine checkRow row463 ?_
  refine checkRow row467 ?_
  refine checkRow row479 ?_
  refine checkRow row487 ?_
  refine checkRow row491 ?_
  refine checkRow row499 ?_
  refine checkRow row503 ?_
  refine checkRow row509 ?_
  refine checkRow row521 ?_
  refine checkRow row523 ?_
  refine checkRow row541 ?_
  refine checkRow row547 ?_
  refine checkRow row557 ?_
  refine checkRow row563 ?_
  refine checkRow row569 ?_
  refine checkRow row571 ?_
  refine checkRow row577 ?_
  refine checkRow row587 ?_
  refine checkRow row593 ?_
  refine checkRow row599 ?_
  refine checkRow row601 ?_
  refine checkRow row607 ?_
  refine checkRow row613 ?_
  refine checkRow row617 ?_
  refine checkRow row619 ?_
  refine checkRow row631 ?_
  refine checkRow row641 ?_
  refine checkRow row643 ?_
  refine checkRow row647 ?_
  refine checkRow row653 ?_
  refine checkRow row659 ?_
  refine checkRow row661 ?_
  refine checkRow row673 ?_
  refine checkRow row677 ?_
  refine checkRow row683 ?_
  refine checkRow row691 ?_
  refine checkRow row701 ?_
  refine checkRow row709 ?_
  refine checkRow row719 ?_
  refine checkRow row727 ?_
  refine checkRow row733 ?_
  refine checkRow row739 ?_
  refine checkRow row743 ?_
  refine checkRow row751 ?_
  refine checkRow row757 ?_
  refine checkRow row761 ?_
  refine checkRow row769 ?_
  refine checkRow row773 ?_
  refine checkRow row787 ?_
  refine checkRow row797 ?_
  refine checkRow row809 ?_
  refine checkRow row811 ?_
  refine checkRow row821 ?_
  refine checkRow row823 ?_
  refine checkRow row827 ?_
  refine checkRow row829 ?_
  refine checkRow row839 ?_
  refine checkRow row853 ?_
  refine checkRow row857 ?_
  refine checkRow row859 ?_
  refine checkRow row863 ?_
  refine checkRow row877 ?_
  refine checkRow row881 ?_
  simp [Valid]

theorem table_counts (p : ℕ) (hp : p.Prime) (hle : p ≤ 881) :
    count p = lookupCount p :=
  all_rows (p, lookupCount p) (prime_mem p hp hle)

#print axioms table_counts
end BSD.Curve501029A1
