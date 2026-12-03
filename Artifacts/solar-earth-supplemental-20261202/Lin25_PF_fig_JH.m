close all; clear;


addpath('~ldong/mcode/color_brewer/'); %colormap(brewermap([],'YlGnBu'))
dash_dir = '/glade/work/ldong/DASH/Lin25_PF/';
plt_dir = dash_dir;
        ncfn = 'PF_fig_JH.nc';
        % varnames = {'PF_Tpd', 'JH_Tpd', 'PF_Ped', 'JH_Ped', 'xi', 'yi', 'xISP', 'yISP', 'avg_joun', 'avg_facn', 'potn_avg', 'TPODCs', 'FAC_avg', 'iR0'};
        ncname = [dash_dir,ncfn]; disp(ncname);
        ncid = netcdf.open(ncname,'NC_NOWRITE'); 
        info = ncinfo(ncname);
        varnames = {}; % store all available variable names.
        for ii=1:size(info.Variables,2)
            varnames{ii} = info.Variables(ii).Name;
            disp([num2str(ii,'%02d'),' ',info.Variables(ii).Name]); 
        end

        for ii=1:length(varnames)
            varid = netcdf.inqVarID(ncid,varnames{ii});   
            eval([varnames{ii},' = netcdf.getVar(ncid,varid);']);
        end
        netcdf.close(ncid);

        %%
    dats = {[-JH_Tpd', PF_Tpd'],[-JH_Ped', PF_Ped']};
    xticklab1 = {'50 s', '100 s', '200 s', '300 s', '500 s', '1000 s', 'Steady'};
    xticklab2 = {'Ped=3 S', 'Ped=5 S', 'Ped=10 S', 'Ped=20 S'};
cl_blu = [0.0000 0.4470 0.7410]; %	'#0072BD'	
cl_ora = [0.8500 0.3250 0.0980]; %	'#D95319'	
cl_yel = [0.9290 0.6940 0.1250]; %	'#EDB120'	
cl_pur = [0.4940 0.1840 0.5560]; %	'#7E2F8E'	
cl_gre = [0.4660 0.6740 0.1880]; %	'#77AC30'	
cl_sky = [0.3010 0.7450 0.9330]; %	'#4DBEEE'	
cl_red = [0.6350 0.0780 0.1840]; %	'#A2142F'	
    hpflim = [0,20]; ptick = 0:2:20;
    hpflim = [-1,1]*14;
    ptick = -12:2:12;
    pticklabs = {};
    for ii=1:length(ptick)
        pticklabs{ii} = num2str(abs(ptick(ii)),'%d');
    end
    lgd = {'Total $\langle S_{D//}\rangle$','Total $\langle S_{A//}\rangle$'};
    dPFs = {PF_Tpd,PF_Ped};
    xticklabs = {xticklab1, xticklab2};
%    ttls = {'(a) \langle S_{D//}\rangle (200 s/5 S)','(b) Average FAC/Convection',...
    ttls = {'(a) Average DC Poynting Flux','(b) Average FAC/Convection',...
        '(c) Period Dependence','(d) Conductance Dependence'};

%    cttls = {'$\frac{<\vec E> \times <d\vec B>}{\mu_0}\cdot \hat{b}_d$ $[mW/m^2]$', '$<J_{//}>$ $[\mu A/m^2]$'};
    cttls = {'$\langle S_{D//}\rangle$ $[mW/m^2]$', '$\langle J_{//}\rangle$ $[\mu A/m^2]$'};
    cmaps = {'*RdBu', '*RdBu'}; % 'Reds'
    lats = 50:10:80;
    cl_lat = 'k';
    cl_con = cl_pur;
    cl_max = cl_gre;
    cl_pa1 = 'k';
    con_lvl = 0.1;
    xt = max(xi(:))*0.9;
    yt = -max(xi(:))*0.6;
    xp = max(xi(:))*0.9;
    yp = max(xi(:))*1.1;
    xt1 = -max(xi(:))*0.9;
    yt1 = max(xi(:))*1.25;
    xt2 = -max(xi(:))*1.1;
    yt2 = max(xi(:))*1.25;
    xm1 = -0.9; xm2 = xm1; xm3 = xm1;
    ym1 = -0.75; ym2 = -0.85; ym3 = -0.95;
    xp1 = -0.8; yp1 = 0.7;
    az = 0; el = 90;
    cls = {}; hps = {};
    lwid = 2; font = 16;

    ibase = 3; % baseline
%    avg_joun = griddata(xISP,yISP,jouns{ibase},xi,yi);
%    avg_facn = facns{ibase};
%    potn_avg = potns{ibase};
    xplts = {xi, xi};
    yplts = {yi, yi};
    [~,ipdc] = max(avg_joun(:));

    varplts = {avg_joun, avg_facn};
    varttls = [TPODCs(ibase), FAC_avg(ibase)];
    hint_units = {' GW',' MA'};
    hint_forms = {'%.1f','%.1f'};
    spalim = [-1,1]*2.5;
    clims = {spalim, [-1,1]*1};
    dpot = 2;
    cl_pot = 'k';
    dds = [-0.1, -0.2];
    dws = [0.6, 0.4];

    nrow = 2; ncol = 2; fpos = [10,10,930,750];
    % pngname = [plt_dir,srun,'_AC_DC_Spar_cmp_iR0',num2str(iR0,'%04d')];
    pngname = [plt_dir,'PF_nDC_AC_Spar_cmp_iR0',num2str(iR0,'%04d')];
    disp(['Plotting ',pngname]);
    fig = figure('Position',fpos,'Visible','on'); 
    for isub = 1:2
        hps{isub} = subplot(nrow,ncol,isub);
        hold on; box off; axis equal tight off; view(az,el);
        set(gca,'LineWidth',lwid,'Fontsize',font);
        colormap(gca,brewermap([],cmaps{isub}));
        pcolor(xplts{isub},yplts{isub},varplts{isub});
        if isub==1
            contour(xplts{isub},yplts{isub},varplts{isub},[1,1]*con_lvl,'color',cl_con,'LineWidth',lwid,'showtext','off');
	    plot(xi(ipdc),yi(ipdc),'x','color',cl_max,'LineWidth',lwid);
        else
            plot_pot(xplts{isub},yplts{isub},potn_avg,dpot,cl_pot,lwid/2);
        end
        plotion1(cl_lat,lats);
        shading flat;
        cls{isub} = colorbar;
        clim(clims{isub});
        ylabel(cls{isub}, cttls{isub},'Interpreter','latex');
        title(ttls{isub});
        text(xm1,ym1,['Total: ',num2str(varttls(isub),hint_forms{isub}),hint_units{isub}],'Fontsize',font-2,'FontWeight','Bold');
        if isub==1
            % title(srunttls{ibase});
            text(xm2,ym2,['Peak: ',num2str(max(varplts{isub}(:)),'%.1f'),' mW/m^2'],'Fontsize',font-2,'FontWeight','Bold','color',cl_max);
            text(xm3,ym3,['Contour: ',num2str(con_lvl,'%.1f'),' mW/m^2'],'Fontsize',font-2,'FontWeight','Bold','color',cl_con);
        else
            var_plt = potn_avg;
            mima_unit = ' kV'; % mW/m^2
            mima_form = '%.1f';
            text(xm2,ym2,['max: ',num2str(max(var_plt(:)),mima_form),mima_unit],'Fontsize',font-2,'FontWeight','bold');
            text(xm3,ym3,['min: ',num2str(min(var_plt(:)),mima_form),mima_unit],'Fontsize',font-2,'FontWeight','bold');
        end
        % text(xp1,yp1,panlabs{isub},'Fontsize',font-2,'FontWeight','Bold','color',cl_pa1);
    end

    for isub = 3:4
        iplt = isub-2;
        dat_plt = dats{iplt};
        xplt = 1:size(dat_plt,1);
        subplot(nrow,ncol,isub);
        hold on; box on; grid on; axis tight;
        set(gca,'LineWidth',lwid,'Fontsize',font);
        bar(xplt+dds(isub-2),dat_plt, dws(isub-2), 'stacked');
%        bar(xplt+0.2,dPFs{iplt},0.38);
        
        % Label axes
        xlim([0.5,size(dat_plt,1)+0.5]);
        %ylim([0,max(sum(dat_plt,2))]);
        ylim(hpflim);
        % xlabel('\Sigma_P');
        set(gca,'xtick',1:size(dat_plt,1),'xticklabel',xticklabs{iplt},'ytick',ptick,'yticklabel',pticklabs);
    %    set(gca,'xticklabel',{'3 S', '5 S', '10 S', '20 S'});
        if isub==3
            ylabel('Hemispheric Total [GW]');
        end
        title(ttls{isub});
        if iplt==2 || 1
            hlg = legend(lgd,'Interpreter','latex');
        end
        % text(0.8,10,panlabs{isub},'Fontsize',font-2,'FontWeight','bold');
    end
    print(fig,pngname,'-dpng');

