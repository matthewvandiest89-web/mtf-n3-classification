"""Smoke test of lib.py / families.py (Andrasfai and word graphs, Vega graphs vs. the Groetzsch graph, the Chvatal
graph, the sporadic graphs and the families F_r): asserts plus a printed table.  Uses networkx for reference graphs.
Not used by the paper; no committed log.
usage: python3 test_basic.py"""
import networkx as nx
from lib import *
from families import *
# Andrasfai / word graph
for k in range(1,7):
    G=andrasfai(k); W=word_graph(3*k-1)
    assert is_iso(G,W) and maximal_tf(G) and twin_free(G), k
    assert all(len(a)==k for a in G)
for n in range(2,20):
    W=word_graph(n)
    print(n, n%3, 'MTF',maximal_tf(W),'twinfree',twin_free(W))
# Vega
myc=nx.mycielskian(nx.cycle_graph(5)); myc=[set(myc[v]) for v in range(11)]
for i in (2,3,4):
    for mu in (0,1):
        for nu in (0,1):
            V=vega(i,mu,nu)
            print('Vega',i,mu,nu,'n',len(V),'MTF',maximal_tf(V),'twinfree',twin_free(V),'chi',chromatic_number(V), classify_weights(V)[0])
print('Grotzsch iso', is_iso(vega(2,1,1),myc), 'V2^10 iso V2^01', is_iso(vega(2,1,0),vega(2,0,1)), is_iso(vega(3,1,0),vega(3,0,1)))
ch=nx.chvatal_graph(); ch=[set(ch[v]) for v in range(12)]
print('chvatal', is_iso(ch,g6_decode(SPORADIC['L1 (Chvatal)'])), is_iso(ch, chvatal()))
for nm,s in list(SPORADIC.items())+[('X16',X16)]:
    G=g6_decode(s); assert g6_encode(G)==s
    v=classify_weights(G)
    print(nm,len(G),'MTF',maximal_tf(G),'tf',twin_free(G),'chi',chromatic_number(G),v[0],'hexframes',len(hexagon_frames(G)),'strict',[frame_is_strict(G,h) for h in hexagon_frames(G)], 'degs',sorted(len(a) for a in G))
for r in (1,2,3):
    for wd in ('120','0120','1201','01201'):
        G,names=F(r,wd)
        v=classify_weights(G)
        print('F',r,wd,len(G),g6_encode(G),'MTF',maximal_tf(G),'tf',twin_free(G),'chi',chromatic_number(G),v[0],'frames',len(hexagon_frames(G)),[frame_is_strict(G,h) for h in hexagon_frames(G)])
print(is_iso(F(1,'0120')[0],g6_decode('LsaAR@oK_m?{B[')), is_iso(F(1,'01201')[0],g6_decode('MsaABHoN_aBWBi@J?')), is_iso(F(2,'0120')[0],g6_decode('OsaCAH_[BoFGEwA{?^?Lw')), is_iso(F(2,'01201')[0],g6_decode('PsaCA@c[BwFwCGEw@yOGe?}?')), is_iso(F(1,'120')[0],g6_decode('KsaAb@wJ_y?{')), is_iso(F(1,'0120')[0],F(1,'1201')[0]))
