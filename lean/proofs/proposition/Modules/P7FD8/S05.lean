import P7FD8.Check

private theorem r_690_692 : checkRange 690 3 = true := by decide +kernel
private theorem r_693_695 : checkRange 693 3 = true := by decide +kernel
private theorem r_696_698 : checkRange 696 3 = true := by decide +kernel
private theorem r_699_701 : checkRange 699 3 = true := by decide +kernel
private theorem r_702_704 : checkRange 702 3 = true := by decide +kernel
private theorem r_705_707 : checkRange 705 3 = true := by decide +kernel
private theorem r_708_710 : checkRange 708 3 = true := by decide +kernel
private theorem r_711_713 : checkRange 711 3 = true := by decide +kernel
private theorem r_714_716 : checkRange 714 3 = true := by decide +kernel
private theorem r_717_719 : checkRange 717 3 = true := by decide +kernel
private theorem r_720_722 : checkRange 720 3 = true := by decide +kernel
private theorem r_723_725 : checkRange 723 3 = true := by decide +kernel
private theorem r_726_728 : checkRange 726 3 = true := by decide +kernel
private theorem r_729_731 : checkRange 729 3 = true := by decide +kernel
private theorem r_732_734 : checkRange 732 3 = true := by decide +kernel
private theorem r_735_737 : checkRange 735 3 = true := by decide +kernel
private theorem r_738_740 : checkRange 738 3 = true := by decide +kernel
private theorem r_741_743 : checkRange 741 3 = true := by decide +kernel
private theorem r_744_746 : checkRange 744 3 = true := by decide +kernel
private theorem r_747_749 : checkRange 747 3 = true := by decide +kernel
private theorem r_750_752 : checkRange 750 3 = true := by decide +kernel
private theorem r_753_754 : checkRange 753 2 = true := by decide +kernel

theorem slice_S05 (n : Nat) (h1 : 690 ≤ n) (h2 : n < 755) : checkRow n = true :=
  if h : n < 693 then checkRange_sound r_690_692 n (by omega) (by omega)
  else
  if h : n < 696 then checkRange_sound r_693_695 n (by omega) (by omega)
  else
  if h : n < 699 then checkRange_sound r_696_698 n (by omega) (by omega)
  else
  if h : n < 702 then checkRange_sound r_699_701 n (by omega) (by omega)
  else
  if h : n < 705 then checkRange_sound r_702_704 n (by omega) (by omega)
  else
  if h : n < 708 then checkRange_sound r_705_707 n (by omega) (by omega)
  else
  if h : n < 711 then checkRange_sound r_708_710 n (by omega) (by omega)
  else
  if h : n < 714 then checkRange_sound r_711_713 n (by omega) (by omega)
  else
  if h : n < 717 then checkRange_sound r_714_716 n (by omega) (by omega)
  else
  if h : n < 720 then checkRange_sound r_717_719 n (by omega) (by omega)
  else
  if h : n < 723 then checkRange_sound r_720_722 n (by omega) (by omega)
  else
  if h : n < 726 then checkRange_sound r_723_725 n (by omega) (by omega)
  else
  if h : n < 729 then checkRange_sound r_726_728 n (by omega) (by omega)
  else
  if h : n < 732 then checkRange_sound r_729_731 n (by omega) (by omega)
  else
  if h : n < 735 then checkRange_sound r_732_734 n (by omega) (by omega)
  else
  if h : n < 738 then checkRange_sound r_735_737 n (by omega) (by omega)
  else
  if h : n < 741 then checkRange_sound r_738_740 n (by omega) (by omega)
  else
  if h : n < 744 then checkRange_sound r_741_743 n (by omega) (by omega)
  else
  if h : n < 747 then checkRange_sound r_744_746 n (by omega) (by omega)
  else
  if h : n < 750 then checkRange_sound r_747_749 n (by omega) (by omega)
  else
  if h : n < 753 then checkRange_sound r_750_752 n (by omega) (by omega)
  else
  checkRange_sound r_753_754 n (by omega) (by omega)
