import P7FD8.Check

private theorem r_610_613 : checkRange 610 4 = true := by decide +kernel
private theorem r_614_617 : checkRange 614 4 = true := by decide +kernel
private theorem r_618_621 : checkRange 618 4 = true := by decide +kernel
private theorem r_622_625 : checkRange 622 4 = true := by decide +kernel
private theorem r_626_629 : checkRange 626 4 = true := by decide +kernel
private theorem r_630_633 : checkRange 630 4 = true := by decide +kernel
private theorem r_634_637 : checkRange 634 4 = true := by decide +kernel
private theorem r_638_641 : checkRange 638 4 = true := by decide +kernel
private theorem r_642_645 : checkRange 642 4 = true := by decide +kernel
private theorem r_646_649 : checkRange 646 4 = true := by decide +kernel
private theorem r_650_653 : checkRange 650 4 = true := by decide +kernel
private theorem r_654_657 : checkRange 654 4 = true := by decide +kernel
private theorem r_658_661 : checkRange 658 4 = true := by decide +kernel
private theorem r_662_665 : checkRange 662 4 = true := by decide +kernel
private theorem r_666_669 : checkRange 666 4 = true := by decide +kernel
private theorem r_670_673 : checkRange 670 4 = true := by decide +kernel
private theorem r_674_677 : checkRange 674 4 = true := by decide +kernel
private theorem r_678_681 : checkRange 678 4 = true := by decide +kernel
private theorem r_682_685 : checkRange 682 4 = true := by decide +kernel
private theorem r_686_689 : checkRange 686 4 = true := by decide +kernel

theorem slice_S04 (n : Nat) (h1 : 610 ≤ n) (h2 : n < 690) : checkRow n = true :=
  if h : n < 614 then checkRange_sound r_610_613 n (by omega) (by omega)
  else
  if h : n < 618 then checkRange_sound r_614_617 n (by omega) (by omega)
  else
  if h : n < 622 then checkRange_sound r_618_621 n (by omega) (by omega)
  else
  if h : n < 626 then checkRange_sound r_622_625 n (by omega) (by omega)
  else
  if h : n < 630 then checkRange_sound r_626_629 n (by omega) (by omega)
  else
  if h : n < 634 then checkRange_sound r_630_633 n (by omega) (by omega)
  else
  if h : n < 638 then checkRange_sound r_634_637 n (by omega) (by omega)
  else
  if h : n < 642 then checkRange_sound r_638_641 n (by omega) (by omega)
  else
  if h : n < 646 then checkRange_sound r_642_645 n (by omega) (by omega)
  else
  if h : n < 650 then checkRange_sound r_646_649 n (by omega) (by omega)
  else
  if h : n < 654 then checkRange_sound r_650_653 n (by omega) (by omega)
  else
  if h : n < 658 then checkRange_sound r_654_657 n (by omega) (by omega)
  else
  if h : n < 662 then checkRange_sound r_658_661 n (by omega) (by omega)
  else
  if h : n < 666 then checkRange_sound r_662_665 n (by omega) (by omega)
  else
  if h : n < 670 then checkRange_sound r_666_669 n (by omega) (by omega)
  else
  if h : n < 674 then checkRange_sound r_670_673 n (by omega) (by omega)
  else
  if h : n < 678 then checkRange_sound r_674_677 n (by omega) (by omega)
  else
  if h : n < 682 then checkRange_sound r_678_681 n (by omega) (by omega)
  else
  if h : n < 686 then checkRange_sound r_682_685 n (by omega) (by omega)
  else
  checkRange_sound r_686_689 n (by omega) (by omega)
