"use strict";

const NBMIN = 10;
const NBMAX = 20;

let triWidth, triHeight; // length of triangle side and altitude
let maxWidth;

let canv, ctx; // canvas and context
let ctxAnim; //  context for animation canvas

let maxx, maxy; // canvas dimensions

let grid, interfs, lines;
let nbx, nby;
let hnbx, hnby; // number of triangles in the half of the width, height of the canvas
let bgGr;
let messages;

// shortcuts for Math.
const mrandom = Math.random;
const mfloor = Math.floor;
const mround = Math.round;
const mceil = Math.ceil;
const mabs = Math.abs;
const mmin = Math.min;
const mmax = Math.max;

const mPI = Math.PI;
const mPIS2 = Math.PI / 2;
const m2PI = Math.PI * 2;
const msin = Math.sin;
const mcos = Math.cos;
const matan2 = Math.atan2;

const mhypot = Math.hypot;
const msqrt = Math.sqrt;

const rac3 = msqrt(3);
const rac3s2 = rac3 / 2;
const mPIS3 = Math.PI / 3;

const sinPIS6 = 0.5;
const cosPIS6 = rac3s2;
const sinPIS3 = cosPIS6;
const cosPIS3 = sinPIS6;
const perpendiculars = [
  [
    { x: -rac3s2, y: 0.5 },
    { x: 0, y: -1 },
    { x: rac3s2, y: 0.5 }
  ],
  [
    { x: -rac3s2, y: -0.5 },
    { x: 0, y: 1 },
    { x: rac3s2, y: -0.5 }
  ]
];

//------------------------------------------------------------------------

function alea(mini, maxi) {
  // random number in given range

  if (typeof maxi == "undefined") return mini * mrandom(); // range 0..mini

  return mini + mrandom() * (maxi - mini); // range mini..maxi
}
// - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -
function intAlea(mini, maxi) {
  // random integer in given range (mini..maxi - 1 or 0..mini - 1)
  //
  if (typeof maxi == "undefined") return mfloor(mini * mrandom()); // range 0..mini - 1
  return mini + mfloor(mrandom() * (maxi - mini)); // range mini .. maxi - 1
}
// - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -

/* returns lerp point between p0 and p1,
      alpha = 0 will return p0, alpha = 1 will return p1
      values of alpha outside [0,1] may be used to compute points outside the p0-p1 segment
    */
function lerp(p0, p1, alpha) {
  return {
    x: (1 - alpha) * p0.x + alpha * p1.x,
    y: (1 - alpha) * p0.y + alpha * p1.y
  };
} // function lerp

// - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -
function arrayShuffle(array) {
  /* randomly changes the order of items in an array
         only the order is modified, not the elements
      */
  let k1, temp;
  for (let k = array.length - 1; k >= 1; --k) {
    k1 = intAlea(0, k + 1);
    temp = array[k];
    array[k] = array[k1];
    array[k1] = temp;
  } // for k
  return array;
} // arrayShuffle

//------------------------------------------------------------------------
class Triangle {
  /* numbering of vertices / edges

            0                        2---1---1
           / \                        \     /
          2   0                        2   0
         /     \                        \ /
        2---1---1                        0
*/

  constructor(kx, ky, color) {
    this.color = color ? color : `hsl(${intAlea(360)},100%,50%)`;
    this.kx = kx;
    this.ky = ky;
    this.kxc = kx - hnbx;
    this.kyc = ky - hnby;
    this.upsideDown = (this.kxc + this.kyc) & 1; // 0 or 1
    this.setXY();
  }

  // - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -

  setXY() {
    let xa, ya, vertices, deltay, upsideDown;

    // centre of this triangle (middle of height, not gravity centre)
    this.ya = ya = maxy / 2 + this.kyc * triHeight;
    this.xa = xa = maxx / 2 + (this.kxc * triWidth) / 2;

    this.vertices = vertices = [];
    deltay = triHeight / 2;
    if (this.upsideDown) deltay = -deltay;

    vertices[0] = { x: xa, y: ya - deltay };
    vertices[1] = { x: xa + triWidth / 2, y: ya + deltay };
    vertices[2] = { x: xa - triWidth / 2, y: ya + deltay };
  }

  // - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -

  setNeighbors() {
    /* to be called only after the whole grid has been created */
    let kx, ky;
    this.neighbors = [];
    this.nbNeighbors = 0;
    for (let k = 0; k < 3; ++k) {
      kx = this.kx + [1, 0, -1][k];
      ky =
        this.ky +
        [
          [0, 1, 0],
          [0, -1, 0]
        ][this.upsideDown][k];
      this.neighbors[k] =
        kx < 0 || kx >= nbx || ky < 0 || ky >= nby ? false : grid[ky][kx];
      if (this.neighbors[k]) ++this.nbNeighbors;
    } // for k
  } // Triangle.setNeighbor

  // - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -
  setOne112(side, value) {
    // sets value of this.aab[side] and the matching neighbor (if any) too
    const interf = { tri: this, side, lines: [] };
    this.aab[side] = value;
    if (this.neighbors[side]) {
      this.neighbors[side].aab[2 - side] = value;
      interf.otherTri = this.neighbors[side];
      interf.otherSide = 2 - side;
    }
    if (value == 1) {
      interfs.push(interf);
      interf.tri.interf = interf;
      this.setSides01();
      if (interf.otherTri) {
        interf.otherTri.interf = interf;
        interf.otherTri.setSides01();
      }
    }
  } // setOne112

  // - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -
  setSides01() {
    /* once side with value 1 is defined, mark sides whith value 0 as side0 or side1 */
    const base = this.aab.indexOf(1);
    this.lines = [];
    this.base = base;
    if (this.upsideDown) {
      this.side0 = (base + 2) % 3;
      this.side1 = (base + 1) % 3;
    } else {
      this.side0 = (base + 1) % 3;
      this.side1 = (base + 2) % 3;
    }
  }

  set112() {
    /* sets 3 values of this.aab, taking into account the already filled values and the constraints relative to the neighborhood
     */
    let neigh, possible, choice;
    const zeroes = [];
    const ones = [];
    const empty = [];

    // count 1s and 0s already present
    for (let k = 0; k < 3; ++k) {
      if (this.aab[k] === 0) zeroes.push(k);
      else if (this.aab[k] === 1) ones.push(k);
      else empty.push(k);
    }

    if (empty.length == 0) {
      // already completed
      return; // already completed, ok
    }

    if (ones.length == 1) {
      // already a 1, no choice
      empty.forEach((s) => this.setOne112(s, 0));
      return;
    }
    // no "1" already present. Check empty edges to check if 1 are possible
    possible = [];
    empty.forEach((s) => {
      neigh = this.neighbors[s];
      if (!neigh || !neigh.aab.includes(1)) possible.push(s);
    });
    choice = possible[intAlea(possible.length)];
    this.setOne112(choice, 1);
    empty.splice(empty.indexOf(choice), 1);
    // fill the rest with 0
    while (empty.length > 0) {
      choice = empty.pop();
      this.setOne112(choice, 0);
    }
  } // set112
  // - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -

  draw(lineWidth, color1, color2) {
    ctx.lineWidth = lineWidth;
    for (let k = 0; k < 3; ++k) {
      ctx.beginPath();
      ctx.moveTo(this.vertices[k].x, this.vertices[k].y);
      ctx.lineTo(this.vertices[(k + 1) % 3].x, this.vertices[(k + 1) % 3].y);
      ctx.strokeStyle = this.aab[k] ? color1 : color2;
      ctx.stroke();
    } // for k
  } // draw

  // - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - - -
  setPoints() {
    this.points = [];
    for (let edge = 0; edge < 3; ++edge) {
      this.points[edge] = lerp(
        this.vertices[edge],
        this.vertices[(edge + 1) % 3],
        0.5
      );
    }
  } // setPoints
} // class Triangle

//------------------------------------------------------------------------

function rndColor() {
  return `hsl(${intAlea(360)},${intAlea(70, 100)}%,${intAlea(35, 65)}%)`;
}

//------------------------------------------------------------------------

function createGrid() {
  let kx1, ky1, cell;
  let stackDist = [];
  grid = [];
  interfs = [];

  for (let ky = 0; ky < nby; ++ky) {
    grid[ky] = [];
    for (let kx = 0; kx < nbx; ++kx) {
      grid[ky][kx] = new Triangle(kx, ky);
    } // for kx
  } // for ky

  grid.forEach((line) => line.forEach((tri) => tri.setNeighbors()));
  grid.forEach((line) => line.forEach((tri) => (tri.aab = [])));
  grid.forEach((line) => line.forEach((tri) => tri.set112()));
} // createGrid

//------------------------------------------------------------------------
function makeLines() {
  let line;
  const lines = [];

  interfs.forEach((interf) => {
    /* only start from an edge of the grid */
    /* at least one side of side.tri or side.otherTri must not exist */

    if (
      (!interf.otherTri || !interf.otherTri.neighbors[interf.otherTri.side0]) &&
      interf.tri.neighbors[interf.tri.side0]
    ) {
      line = tryLine(interf.tri, 0);
      if (line) lines.push(line);
    }
    if (
      (!interf.otherTri || !interf.otherTri.neighbors[interf.otherTri.side1]) &&
      interf.tri.neighbors[interf.tri.side1]
    ) {
      line = tryLine(interf.tri, 1);
      if (line) lines.push(line);
    }
    if (!interf.otherTri) return;
    if (
      interf.otherTri.neighbors[interf.otherTri.side0] &&
      !interf.tri.neighbors[interf.tri.side0]
    ) {
      line = tryLine(interf.otherTri, 0);
      if (line) lines.push(line);
    }
    if (
      interf.otherTri.neighbors[interf.otherTri.side1] &&
      !interf.tri.neighbors[interf.tri.side1]
    ) {
      line = tryLine(interf.otherTri, 1);
      if (line) lines.push(line);
    }
  });
  return lines;

  function tryLine(tri, sd) {
    let pstart, pmid, pend, seg;
    const line = { segs: [], hue: intAlea(360), sat: intAlea(50, 100) };
    // sd is 0 or 1 meaning side after or before base turning cw

    if (tri.lines[sd]) return; // already done, forget it
    while (true) {
      tri.lines[sd] = line;
      pmid = tri.points[tri.base];
      let side = [[tri.side0], [tri.side1]][sd];
      let nextTri = tri.neighbors[side];
      if (!nextTri) {
        seg = { pstart, pmid };
        line.segs.push(seg);
        return line;
      }
      let nextSd = nextTri.side0 == 2 - side ? 0 : 1;
      nextTri.lines[nextSd] = line;
      let pTarget = nextTri.points[nextTri.base];
      pend = lerp(pmid, pTarget, 0.5);
      seg = { pstart, pmid, pend };
      if (pstart === undefined) delete seg.pstart;
      line.segs.push(seg);
      pstart = pend;
      tri = nextTri.neighbors[nextTri.base];
      if (tri === false) {
        seg = { pstart, pmid: pTarget };
        line.segs.push(seg);
        return line;
      }
      sd = nextSd;
    }
  } // tryLine
} // makeLines
//------------------------------------------------------------------------
function makePath(line) {
  let pth = new Path2D();
  line.path = pth;

  pth.moveTo(line.segs[0].pmid.x, line.segs[0].pmid.y);
  line.segs.forEach((seg) => {
    if (!seg.pstart) {
      // initial segment, line
      pth.lineTo(seg.pend.x, seg.pend.y);
    } else if (!seg.pend) {
      // final segment, line
      pth.lineTo(seg.pmid.x, seg.pmid.y);
    } else {
      // normal segment
      pth.quadraticCurveTo(seg.pmid.x, seg.pmid.y, seg.pend.x, seg.pend.y);
    }
  });
}
//------------------------------------------------------------------------
//------------------------------------------------------------------------
function startExpl() {
  animExpl({ message: "start" });
}

let animExpl;
{
  const pages = [];
  let explState = 0;

  function displayPage(page) {
    /* give fake name to hide all pages */
    pages.forEach(
      (pagename) => (document.getElementById(pagename).style.display = "none")
    );
    if (pages.includes(page))
      document.getElementById(page).style.display = "block";
  } // displayPage

  animExpl = function (message) {
    if (message === undefined) {
      // reset
      document.querySelectorAll("div.explic").forEach((page) => {
        pages.push(page.id);
        let butt = page.querySelector(".next");
        if (butt) butt.addEventListener("click", nextExplic);
        butt = page.querySelector(".end");
        if (butt) butt.addEventListener("click", endExplic);
      });

      displayPage("none");
      return;
    }

    switch (explState) {
      case 0:
        if (message.message != "start") return;
        document.getElementById("start").style.display = "none";
        displayPage("explic1");
        maxx = window.innerWidth;
        maxy = window.innerHeight;
        canv.width = maxx;
        canv.height = maxy;
        messages.push({ message: "goto", step: 10 });
        ++explState;

        break;

      case 1:
        if (message.message != "next") return;
        displayPage("explic2");
        messages.push({ message: "goto", step: 20 });
        ++explState;
        break;

      case 2:
        if (message.message != "next") return;
        displayPage("explic3");
        messages.push({ message: "goto", step: 30 });
        ++explState;
        break;

      case 3:
        if (message.message != "next") return;
        displayPage("explic4");
        messages.push({ message: "goto", step: 40 });
        ++explState;
        break;

      case 4:
        if (message.message != "next") return;
        displayPage("explic5");
        messages.push({ message: "goto", step: 50 });
        ++explState;
        break;

      case 5:
        if (message.message != "next") return;
        displayPage("explic6");
        messages.push({ message: "goto", step: 60 });
        ++explState;
        break;

      case 6:
        if (message.message != "next") return;
        displayPage("explic7");
        messages.push({ message: "goto", step: 70 });
        ++explState;
        break;
    } // switch
  }; // function animExpl

  function nextExplic() {
    animExpl({ message: "next" });
  }
  function endExplic() {
    displayPage("none");
    messages.push({ message: "redraw" });
  }
} // scope block for animExplt
animExpl();
//------------------------------------------------------------------------
//------------------------------------------------------------------------

let animate;

{
  // scope for animate

  let animState;
  let ntris, kntris;
  let tInit, nstot;
  let nlines;

  animate = function (tStamp) {
    const message = messages.shift();
    let prog;

    window.requestAnimationFrame(animate);

    if (message && message.message == "reset") animState = 0;
    if (message && message.message == "click" && animState == 2) animState = 0;
    if (message && message.message == "redraw") animState = 1;
    if (message && message.message == "goto") animState = message.step;

    switch (animState) {
      case 0:
        if (startOver()) {
          ++animState;
        }
        break;

      case 1:
        ctx.fillStyle = bgGr;
        ctx.fillRect(0, 0, maxx, maxy);
        lines.forEach((line) => {
          for (let alpha = 1; alpha > 0; alpha -= 2 / maxWidth) {
            let lum = 80 - 60 * alpha;
            ctx.lineWidth = mmax(0.1, maxWidth * alpha);
            ctx.strokeStyle = `hsl(${line.hue} ${line.sat}% ${lum}%)`;
            ctx.stroke(line.path);
          }
        });
        ++animState;
        break;

      case 10 /* triangles */:
        ctx.fillStyle = bgGr;
        ctx.fillRect(0, 0, maxx, maxy);
        ntris = [];
        grid.forEach((row) => row.forEach((tri) => ntris.push(tri)));
        arrayShuffle(ntris);
        kntris = 0;
        tInit = tStamp;
        ++animState;

      case 11:
        while (
          kntris < ntris.length &&
          (tStamp - tInit) / 3000 > kntris / ntris.length
        ) {
          ntris[kntris].draw(0.75, "#fff", "#fff");
          ++kntris;
        }
        if (kntris >= ntris.length) ++animState;
        break;

      case 20: // red/white
        while (kntris < ntris.length) {
          ntris[kntris].draw(0.75, "#fff", "#fff");
          ++kntris;
        }
        kntris = 0;
        tInit = tStamp;
        ++animState;

      case 21:
        while (
          kntris < ntris.length &&
          (tStamp - tInit) / 3000 > kntris / ntris.length
        ) {
          ntris[kntris].draw(1.2, "#f44", "#4f4");
          ++kntris;
        }
        if (kntris >= ntris.length) ++animState;
        break;

      case 30: // connecting middles of red edges
        ctx.fillStyle = bgGr;
        ctx.fillRect(0, 0, maxx, maxy);
        ntris.forEach((tri) => tri.draw(0.7, "#f44", "#4f4")); // redraw all red/green, but thinner
        ctx.fillStyle = "#f44";
        ntris.forEach((tri) => {
          ctx.beginPath();
          ctx.arc(tri.points[tri.base].x, tri.points[tri.base].y, 1, 0, m2PI);
          ctx.fill();
        });
        nlines = [];
        lines.forEach((line) => {
          for (let k = 0; k < line.segs.length - 1; ++k) {
            nlines.push([line.segs[k].pmid, line.segs[k + 1].pmid]);
          }
        });
        arrayShuffle(nlines);
        kntris = 0;
        tInit = tStamp;
        ++animState;

      case 31:
        ctx.lineWidth = 1.5;
        ctx.strokeStyle = "#ff4";
        while (
          kntris < nlines.length &&
          (tStamp - tInit) / 6000 > kntris / nlines.length
        ) {
          ctx.beginPath();
          ctx.moveTo(nlines[kntris][0].x, nlines[kntris][0].y);
          ctx.lineTo(nlines[kntris][1].x, nlines[kntris][1].y);
          ctx.stroke();
          ++kntris;
        }
        if (kntris >= ntris.length) ++animState;
        break;

      case 40: // triangles vanishing
        tInit = tStamp;
        ++animState;

      case 41:
        ctx.fillStyle = bgGr;
        ctx.fillRect(0, 0, maxx, maxy);
        let lw = 0.7 * (1 - (tStamp - tInit) / 3000);
        if (lw > 0) ntris.forEach((tri) => tri.draw(lw, "#f44", "#4f4")); // redraw all red/green, but thinner and thinner
        ctx.lineWidth = 1.5;
        ctx.strokeStyle = "#ff4";
        nstot = 0;
        lines.forEach((line) => {
          ctx.beginPath();
          line.segs.forEach((seg, k) => {
            if (k == 0) ctx.moveTo(seg.pmid.x, seg.pmid.y);
            else {
              ctx.lineTo(seg.pmid.x, seg.pmid.y);
              ++nstot;
            }
          });
          ctx.stroke();
        });
        if (lw <= 0) ++animState;
        break;

      case 50: // lines appearing
        tInit = tStamp;
        ++animState;

      case 51:
        ctx.fillStyle = bgGr;
        ctx.fillRect(0, 0, maxx, maxy);
        let nprogr = (nstot * (tStamp - tInit)) / 10000;
        let cnt = 0;
        lines.forEach((line) =>
          line.segs.forEach((seg, kseg) => {
            ctx.beginPath();
            if (kseg == 0) return;
            ctx.moveTo(line.segs[kseg - 1].pmid.x, line.segs[kseg - 1].pmid.y);
            ctx.lineTo(seg.pmid.x, seg.pmid.y);
            cnt++;
            if (cnt > nprogr) {
              ctx.strokeStyle = "#ff4";
              ctx.lineWidth = 1.5;
            } else {
              ctx.strokeStyle = `hsl(${line.hue} ${line.sat}% 50%)`;
              ctx.lineWidth = 3;
            }
            ctx.stroke();
          })
        );
        if (nprogr >= nstot) ++animState;
        break;

      case 60: // angles made softer
        tInit = tStamp;
        ctx.fillStyle = bgGr;
        ctx.fillRect(0, 0, maxx, maxy);
        lines.forEach((line) =>
          line.segs.forEach((seg, kseg) => {
            ctx.beginPath();
            if (kseg == 0) return;
            ctx.moveTo(line.segs[kseg - 1].pmid.x, line.segs[kseg - 1].pmid.y);
            ctx.lineTo(seg.pmid.x, seg.pmid.y);
            ctx.strokeStyle = `hsl(${line.hue} ${line.sat}% 50%)`;
            ctx.lineWidth = 3;
            ctx.stroke();
          })
        );

        ++animState;

      case 61:
        prog = mmin(1, (tStamp - tInit) / 2000);
        ctx.fillStyle = bgGr;
        ctx.fillRect(0, 0, maxx, maxy);
        lines.forEach((line, kline) => {
          ctx.beginPath();
          ctx.moveTo(line.segs[0].pmid.x, line.segs[0].pmid.y);
          line.segs.forEach((seg) => {
            if (!seg.pstart) {
              // initial segment, line
              ctx.lineTo(seg.pend.x, seg.pend.y);
            } else if (!seg.pend) {
              // final segment, line
              ctx.lineTo(seg.pmid.x, seg.pmid.y);
            } else {
              // normal segment
              let pa = lerp(seg.pmid, seg.pstart, prog);
              let pb = lerp(seg.pmid, seg.pend, prog);
              ctx.lineTo(pa.x, pa.y);
              ctx.quadraticCurveTo(seg.pmid.x, seg.pmid.y, pb.x, pb.y);
              ctx.lineTo(seg.pend.x, seg.pend.y);
            }
          });
          ctx.strokeStyle = `hsl(${line.hue} ${line.sat}% 50%)`;
          ctx.lineWidth = 3;
          ctx.stroke();
        });
        if (prog == 1) ++animState;

        break;

      case 70:
        ctx.fillStyle = bgGr;
        ctx.fillRect(0, 0, maxx, maxy);
        tInit = tStamp;
        ++animState;

      case 71:
        prog = mmin(1, (tStamp - tInit) / 2000);
        let mwidth = prog * maxWidth + (1 - prog) * 3;

        ctx.fillStyle = bgGr;
        ctx.fillRect(0, 0, maxx, maxy);
        lines.forEach((line) => {
          for (let alpha = 1; alpha > 0; alpha -= 2 / mwidth) {
            let lum = 80 - 60 * alpha;
            ctx.lineWidth = mmax(0.1, mwidth * alpha);
            ctx.strokeStyle = `hsl(${line.hue} ${line.sat}% ${lum}%)`;
            ctx.stroke(line.path);
          }
        });
        if (prog >= 1) ++animState;
        break;
    } // switch
  }; // animate
} // scope for animate

//------------------------------------------------------------------------

function startOver() {
  // canvas dimensions

  maxx = window.innerWidth;
  maxy = window.innerHeight;

  canv.width = maxx;
  canv.height = maxy;
  ctx.lineJoin = "bevel";
  ctx.lineCap = "round";

  bgGr = ctx.createLinearGradient(0, maxy, maxx, 0);
  let hue = intAlea(360);
  bgGr.addColorStop(0, `hsl(${hue} 100% 0%)`);
  bgGr.addColorStop(1, `hsl(${hue} 100% 40%)`);

  triWidth = msqrt(maxx * maxy) / alea(NBMIN, NBMAX);
  triHeight = triWidth * rac3s2;

  hnby = mceil((maxy / triHeight - 1) / 2); // the full array has 2 * hnby + 1 rows
  hnbx = mceil(maxx / triWidth);
  ++hnbx;
  ++hnby;
  // hnbx -= 2;
  // hnby -= 1;

  nbx = 1 + 2 * hnbx;
  nby = 1 + 2 * hnby;

  if (nbx < 3 || nby < 3) return false;

  createGrid();

  grid.forEach((line) => {
    line.forEach((cell) => {
      //          cell.draw();
      cell.setPoints();
    }); // line.forEach
  }); // grid.forEach
  lines = makeLines();
  lines.forEach(makePath);
  arrayShuffle(lines);
  maxWidth = triWidth * alea(0.1, 0.5);
  return true;
} // startOver

//------------------------------------------------------------------------

function mouseClick(event) {
  messages.push({ message: "click" });
} // mouseMove

//------------------------------------------------------------------------
//------------------------------------------------------------------------
// beginning of execution

{
  canv = document.createElement("canvas");
  canv.style.position = "absolute";
  canv.style.display = "none";
  document.body.appendChild(canv);
  ctxAnim = canv.getContext("2d");
} // creation of CANVAS for animation
{
  canv = document.createElement("canvas");
  canv.style.position = "absolute";
  document.body.appendChild(canv);
  ctx = canv.getContext("2d");
} // creation of CANVAS
document.getElementById("start").addEventListener("click", startExpl);

canv.addEventListener("click", mouseClick); // just for initial position
messages = [{ message: "reset" }];
requestAnimationFrame(animate);
