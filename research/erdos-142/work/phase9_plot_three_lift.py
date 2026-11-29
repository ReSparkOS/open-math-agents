"""Render the refined planar tile and its three lift domains."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch, Polygon

from phase9_refined_three_lift import build_cells


def draw(ax, points, color):
    ax.add_patch(Polygon([(float(x),float(y)) for x,y in points], closed=True,
                         facecolor=color,edgecolor="white",linewidth=.85))


def render():
    cells,bases=build_cells()
    navy,teal,red="#34516a","#269082","#cf542e"
    fig,axes=plt.subplots(1,2,figsize=(9,4.8),layout="constrained",
                          gridspec_kw={"width_ratios":[1.12,1]})
    left,right=axes
    for p,color in zip(cells,[navy]*3+[teal]*2+[red]):
        draw(left,p,color)
    left.set(xlim=(0,1),ylim=(0,1),xlabel="$x$",ylabel="$y$",
             title="Planar tile in the unit square")
    left.legend(handles=[Patch(color=navy,label="Retained area"),
                         Patch(color=teal,label="Two restored lifts"),
                         Patch(color=red,label="Additional third lift")],
                fontsize=8,loc="lower left",frameon=False)
    for v,color in [(bases[0],teal),(bases[-1],red)]:
        draw(right,[(1-x,x+y-1.5) for x,y in v],color)
    right.set(xlim=(0,.5),ylim=(0,.36),xlabel="$a=1-v_x$",
              ylabel="$n=v_x+v_y-3/2$",title="Where each lift is used")
    right.annotate("Third lift also used",xy=(.14,.31),xytext=(.20,.35),
                   arrowprops=dict(arrowstyle="->",color="#3c3c3c"),fontsize=8)
    for ax in axes:
        ax.set_aspect("equal")
        ax.spines[["right","top"]].set_visible(False)
        ax.title.set_fontweight("bold")
    output=Path(__file__).resolve().parents[1]/"outputs"/"Refined-three-lift-tile.png"
    fig.savefig(output,dpi=180,bbox_inches="tight",facecolor="white")
    plt.close(fig)


if __name__=="__main__":
    render()
