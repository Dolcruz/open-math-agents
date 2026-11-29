\\ Verify the twelve obstructions to three squares in B - 24*j.
gaps = [[1,3],[1,5],[1,8],[2,8],[2,12],[4,7],[4,10],[5,8],[5,9],[6,12],[11,15],[12,15]];
check(t) = {
  my(a = 24*t[1], b = 24*t[2]);
  my(E = ellinit([0,-a-b,0,a*b,0]));
  my(r = ellrank(E), tors = elltors(E));
  if(r[2] != 0 || tors[1] != 4, error("rank or torsion", t));
  if(issquare(b) && issquare(b-a), error("zero square at last index", t));
  print(t, " ", ellminimalmodel(E)[1..5], " ", r[1..2], " ", tors[2]);
}
foreach(gaps, t, check(t));
