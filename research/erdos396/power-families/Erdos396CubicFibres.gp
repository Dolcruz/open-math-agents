curve(l) = {my(a=4*l*(l^2-1));ellinit([0,12*l^2-3,0,12*l*a,4*a^2])}
checkedrank(e,n) = {my(v=ellrank(e));if(v[1]!=n || v[2]!=n,error("wrong rank bounds"));v}
pull(l,p) = if(#p==1 || p[1]==0,[],[l+4*l*(l^2-1)/p[1],p[2]/p[1]])

outer(l,rank,tors) = {
  my(e=curve(l),t=elltors(e));
  checkedrank(e,rank);
  if(t[1]!=tors || #t[3]!=1,error("wrong torsion"));
  print("ratio ",l," rank ",rank," cyclic torsion ",tors);
  if(rank==0,for(i=1,tors,print(pull(l,ellmul(e,t[3][1],i)))));
}
outer(3,0,9)
outer(9,0,12)
outer(1/3,1,3)
e=curve(1/3);g=[-16/9,16/9];if(!ellisoncurve(e,g)||ellorder(e,g)!=0,error("infinite order"))
print("double of infinite-order point maps to ",pull(1/3,ellmul(e,g,2)))

disc(m) = {
  my(e=ellinit([0,-3*(1+m^2),0,9*m^2,0]),t=elltors(e));
  checkedrank(e,0);
  if(t[1]!=4 || t[2]!=[2,2],error("unexpected discriminant-curve torsion"));
  print("square discriminants, ratio ",m,": rank zero, full rational 2-torsion");
}
for(m=2,8,disc(m))
disc(11)
disc(12)
